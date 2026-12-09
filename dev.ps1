# SPDX-License-Identifier: MIT
[CmdletBinding()]
param(
    [string] $LeanBootstrap,
    [switch] $Clean,
    [switch] $ValidateOnly,
    [Parameter(Mandatory=$true)] [string[]] $Modules
)
$ErrorActionPreference = 'Stop'
if ($PSVersionTable.PSVersion.Major -lt 7 -or !$IsWindows) {
    throw 'PowerShell 7 or later on Windows is required.'
}


Set-StrictMode -Version Latest
$root = (Get-Item -LiteralPath $PSScriptRoot).FullName
if ((Get-Item -LiteralPath $root).Attributes -band [IO.FileAttributes]::ReparsePoint) {
    throw 'The verification source directory cannot be a reparse point.'
}
$forbidden = '\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by)\b|debug\.skipKernelTC'
function Assert-SourcePolicy([string] $Name, [string] $Code) {
    if ($Code -cmatch $forbidden) { throw "Forbidden token '$($Matches[0])' in $Name." }
}

# Self-test the static guard without elaboration or fixture files.
foreach ($bad in @('sorry','admit','axiom','native_decide','unsafe','partial',
                  'implemented_by','debug.skipKernelTC')) {
    $rejected = $false
    try { Assert-SourcePolicy 'guard self-test' "example $bad" }
    catch { $rejected = $true }
    if (!$rejected) { throw 'The source-policy negative control failed.' }
}

$active = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
$done = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
$order = [Collections.Generic.List[string]]::new()
$dependency = @{}
function Find-Module([string] $Name) {
    if ($Name -ceq 'Init' -or $done.Contains($Name)) { return }
    if ($Name -cnotmatch '^(?:(?:Paired|General)\.[A-Za-z][A-Za-z0-9_]*|Audit)$') {
        throw "Unexpected module: $Name"
    }
    if (!$active.Add($Name)) { throw "Circular import: $Name" }
    $rel = $Name.Replace('.','/') + '.lean'
    $file = Get-Item -LiteralPath (Join-Path $root $rel)
    if ($file.PSIsContainer -or ($file.Attributes -band [IO.FileAttributes]::ReparsePoint) -or
        ($file.Directory.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
        throw "Module must be a regular source file under the project: $Name"
    }
    $code = Get-Content -LiteralPath $file.FullName -Raw -Encoding utf8
    Assert-SourcePolicy $Name $code
    $imports = @(foreach ($row in ($code -split '\r?\n')) {
        if ($row -cmatch '^\s*(?:public[ \t]+)?import\b(.*)$') {
            $rest = $Matches[1].Trim()
            if ($rest -cnotmatch '^[A-Za-z][A-Za-z0-9_.]*(?:[ \t]+[A-Za-z][A-Za-z0-9_.]*)*$') {
                throw "Unexpected import syntax in $Name; use explicit module names on one line."
            }
            $rest -split '\s+'
        }
    })
    foreach ($imp in $imports) { Find-Module $imp }
    $dependency[$Name] = $imports
    $null = $active.Remove($Name)
    $null = $done.Add($Name)
    $order.Add($Name)
}

foreach ($name in $Modules) {
    if ($name -ceq 'Init') { throw 'Init alone is not a project verification target.' }
    Find-Module $name
}
if ($ValidateOnly) {
    foreach ($name in $order) { Write-Output "SOURCE OK $name" }
    Write-Output "PASS: $($order.Count) source modules passed policy and import checks only."
    return
}

if (!$LeanBootstrap) {
    $LeanBootstrap = @('../Enter-Lean.ps1', '../../math/Enter-Lean.ps1') |
        ForEach-Object { Join-Path $PSScriptRoot $_ } |
        Where-Object { Test-Path -LiteralPath $_ -PathType Leaf } |
        Select-Object -First 1
}
if (!$LeanBootstrap) { throw 'Supply the path to Enter-Lean.ps1 via -LeanBootstrap.' }
$bootstrap = (Resolve-Path -LiteralPath $LeanBootstrap).Path

if (!('GeneralSpidersVerification.ProcessLimit' -as [type])) {
    Add-Type -TypeDefinition @'
using System;
using System.ComponentModel;
using System.Diagnostics;
using System.Runtime.InteropServices;
using System.Threading.Tasks;

namespace GeneralSpidersVerification {
    public sealed class RunResult {
        public int ExitCode;
        public string Output;
        public string Error;
        public ulong PeakMiB;
    }

    public static class ProcessLimit {
        [StructLayout(LayoutKind.Sequential)] struct MemoryStatus {
            public uint Length, Load;
            public ulong TotalPhysical, AvailablePhysical, TotalPageFile, AvailablePageFile;
            public ulong TotalVirtual, AvailableVirtual, AvailableExtendedVirtual;
        }
        [StructLayout(LayoutKind.Sequential)] struct BasicLimits {
            public long ProcessTime, JobTime;
            public uint Flags;
            public UIntPtr MinWorkingSet, MaxWorkingSet;
            public uint ActiveProcesses;
            public UIntPtr Affinity;
            public uint PriorityClass, SchedulingClass;
        }
        [StructLayout(LayoutKind.Sequential)] struct ExtendedLimits {
            public BasicLimits Basic;
            public ulong ReadOperations, WriteOperations, OtherOperations, ReadBytes, WriteBytes, OtherBytes;
            public UIntPtr ProcessLimit, JobLimit, PeakProcess, PeakJob;
        }
        [DllImport("kernel32.dll", SetLastError = true)]
        static extern bool GlobalMemoryStatusEx(ref MemoryStatus status);
        [DllImport("kernel32.dll", SetLastError = true)]
        static extern IntPtr CreateJobObject(IntPtr attributes, string name);
        [DllImport("kernel32.dll", SetLastError = true)]
        static extern bool SetInformationJobObject(IntPtr job, int type, ref ExtendedLimits limits, uint size);
        [DllImport("kernel32.dll", SetLastError = true)]
        static extern bool QueryInformationJobObject(IntPtr job, int type, ref ExtendedLimits limits,
            uint size, IntPtr returnedLength);
        [DllImport("kernel32.dll", SetLastError = true)]
        static extern bool AssignProcessToJobObject(IntPtr job, IntPtr process);
        [DllImport("kernel32.dll", SetLastError = true)]
        static extern bool TerminateJobObject(IntPtr job, uint exitCode);
        [DllImport("kernel32.dll")]
        static extern bool CloseHandle(IntPtr resource);

        public static ulong AvailableMiB() {
            var status = new MemoryStatus();
            status.Length = (uint)Marshal.SizeOf<MemoryStatus>();
            if (!GlobalMemoryStatusEx(ref status)) throw new Win32Exception();
            return status.AvailablePhysical >> 20;
        }

        public static RunResult Run(string executable, string[] arguments, string directory,
            int limitMiB, int timeoutSeconds) {
            const int extendedClass = 9;
            const uint jobLimitFlags = 0x00002000 | 0x00000200 | 0x00000100 | 0x00000008;
            uint size = (uint)Marshal.SizeOf<ExtendedLimits>();
            var limits = new ExtendedLimits();
            limits.Basic.Flags = jobLimitFlags; // Kill on close, memory caps, one process.
            limits.Basic.ActiveProcesses = 1;
            limits.ProcessLimit = new UIntPtr((ulong)limitMiB << 20);
            limits.JobLimit = limits.ProcessLimit;
            IntPtr job = CreateJobObject(IntPtr.Zero, null);
            if (job == IntPtr.Zero) throw new Win32Exception();
            try {
                if (!SetInformationJobObject(job, extendedClass, ref limits, size))
                    throw new Win32Exception();
                var setup = new ProcessStartInfo(executable) {
                    WorkingDirectory = directory, UseShellExecute = false, CreateNoWindow = true,
                    RedirectStandardOutput = true, RedirectStandardError = true
                };
                foreach (var argument in arguments) setup.ArgumentList.Add(argument);
                using (var process = Process.Start(setup)) {
                    if (process == null) throw new InvalidOperationException("Failed to start.");
                    if (!AssignProcessToJobObject(job, process.Handle)) {
                        int error = Marshal.GetLastWin32Error();
                        if (!process.HasExited) {
                            process.Kill();
                            process.WaitForExit();
                            throw new Win32Exception(error, "Could not impose the memory limit.");
                        }
                    }
                    Task<string> output = process.StandardOutput.ReadToEndAsync();
                    Task<string> errorTask = process.StandardError.ReadToEndAsync();
                    bool finished = process.WaitForExit(1000 * timeoutSeconds);
                    if (!finished) {
                        if (!TerminateJobObject(job, 124) && !process.HasExited) process.Kill();
                        process.WaitForExit();
                    }
                    if (!QueryInformationJobObject(job, extendedClass, ref limits, size, IntPtr.Zero))
                        throw new Win32Exception();
                    return new RunResult {
                        ExitCode = finished ? process.ExitCode : 124,
                        Output = output.GetAwaiter().GetResult(), Error = errorTask.GetAwaiter().GetResult(),
                        PeakMiB = (limits.PeakJob.ToUInt64() + (1UL << 20) - 1) >> 20
                    };
                }
            } finally {
                CloseHandle(job);
            }
        }
    }
}
'@
}

function Invoke-Limited([string] $Program, [string[]] $Argv, [int] $Limit, [int] $Seconds) {
    $available = [GeneralSpidersVerification.ProcessLimit]::AvailableMiB()
    if ($available -lt 700) { throw "At least 700 MiB free RAM is required; found $available MiB." }
    [GeneralSpidersVerification.ProcessLimit]::Run($Program, $Argv, $PSScriptRoot, $Limit, $Seconds)
}

# Share this system-wide mutex with the archived verifier.
$mutex = [Threading.Mutex]::new($false, 'Global\Depth5LeanBuild')
$lock = $false
$priorLeanPath = $env:LEAN_PATH
$priorPath = $env:Path
$build = $null
$cleanCreated = $false
try {
    try { $lock = $mutex.WaitOne([TimeSpan]::FromMinutes(10)) }
    catch [Threading.AbandonedMutexException] { $lock = $true }
    if (!$lock) { throw 'No serial Lean build slot became available.' }

    . $bootstrap
    $lean = (Get-Command lean.exe -CommandType Application | Select-Object -First 1).Source
    $version = Invoke-Limited $lean @('--version') 448 20
    if ($version.ExitCode -ne 0 -or $version.Output -notmatch '\ALean \(version 4\.14\.0(?:,|\))') {
        throw 'Lean 4.14.0 is required.'
    }
    Write-Output $version.Output.Trim()
    Write-Output "Available physical memory at start: $([GeneralSpidersVerification.ProcessLimit]::AvailableMiB()) MiB."

    if ($Clean) {
        $build = Join-Path $root ('.verify-' + [Guid]::NewGuid().ToString('N'))
        $null = New-Item -ItemType Directory -Path $build
        $cleanCreated = $true
    } else {
        $work = Join-Path $root '.release-work'
        $null = [IO.Directory]::CreateDirectory($work)
        if ((Get-Item -LiteralPath $work).Attributes -band [IO.FileAttributes]::ReparsePoint) {
            throw 'The development output directory cannot be a reparse point.'
        }
        $build = Join-Path $work 'dev-build'
        $null = [IO.Directory]::CreateDirectory($build)
        if ((Get-Item -LiteralPath $build).Attributes -band [IO.FileAttributes]::ReparsePoint) {
            throw 'The development build directory cannot be a reparse point.'
        }
    }
    $env:LEAN_PATH = $build
    foreach ($name in $order) {
        $rel = $name.Replace('.','/') + '.lean'
        $out = Join-Path $build ([IO.Path]::ChangeExtension($rel,'.olean'))
        $items = @(Get-Item -LiteralPath (Join-Path $root $rel))
        $items += @(foreach ($imp in $dependency[$name]) {
            if ($imp -cne 'Init') {
                Get-Item -LiteralPath (Join-Path $build ($imp.Replace('.','/')+'.olean'))
            }
        })
        $t = ($items | Sort-Object LastWriteTimeUtc -Descending | Select-Object -First 1).LastWriteTimeUtc
        if (!(Test-Path -LiteralPath $out) -or $t -gt (Get-Item -LiteralPath $out).LastWriteTimeUtc) {
            $null = [IO.Directory]::CreateDirectory((Split-Path -Parent $out))
            $r = Invoke-Limited $lean @('--trust=0','-j1','-M256','-o',$out,$rel) 448 180
            if ($r.Output) { Write-Output $r.Output.TrimEnd() }
            if ($r.Error) { Write-Output $r.Error.TrimEnd() }
            if ($r.ExitCode -ne 0) { throw "Lean rejected $name (exit $($r.ExitCode))." }
            Write-Output "OK $name, peak $($r.PeakMiB) MiB"
        }
    }
} finally {
    $env:LEAN_PATH = $priorLeanPath
    $env:Path = $priorPath
    try {
        if ($cleanCreated -and (Test-Path -LiteralPath $build -PathType Container)) {
            $dir = Get-Item -LiteralPath $build
            if ($dir.Parent.FullName -cne $root -or $dir.Name -cnotmatch '^\.verify-[a-f0-9]{32}$' -or
                ($dir.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
                throw 'Refusing to remove an unverified build path.'
            }
            Remove-Item -LiteralPath $dir.FullName -Recurse -Force
        }
    } finally {
        if ($lock) { $mutex.ReleaseMutex() }
        $mutex.Dispose()
    }
}
