# SPDX-License-Identifier: MIT
[CmdletBinding()]
param(
    [string] $LeanBootstrap,
    [string] $PythonExecutable,
    [string[]] $Modules,
    [switch] $SkipEnumeration,
    [switch] $CheckEnumeration,
    [switch] $TargetedOnly,
    [switch] $ValidateOnly
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
if ($PSVersionTable.PSVersion.Major -lt 7 -or !$IsWindows) {
    throw 'PowerShell 7 or later on Windows is required.'
}
if ($SkipEnumeration -and ($CheckEnumeration -or $TargetedOnly)) {
    throw 'Choose either to skip enumeration or to run it.'
}
if ($ValidateOnly -and ($CheckEnumeration -or $TargetedOnly)) {
    throw 'Source-only validation cannot run enumeration.'
}

function Assert-AxiomPolicy([string] $Report) {
    if ($Report -cmatch "^'[^']+' does not depend on any axioms\.?$") { return }
    if ($Report -cnotmatch "^'[^']+' depends on axioms:\s*\[([^\]]*)\]\s*$") {
        throw 'Malformed Lean axiom report.'
    }
    $allow = @('propext','Classical.choice','Quot.sound')
    foreach ($name in ($Matches[1] -split ',')) {
        $name = $name.Trim()
        if ($name -cnotin $allow) { throw "Unexpected axiom: $name" }
    }
}

# Negative control for the report gate: a Lean proof placeholder must never pass.
$rejected = $false
try { Assert-AxiomPolicy "'verification_negative_control' depends on axioms: [propext, sorryAx]" }
catch { $rejected = $true }
if (!$rejected) { throw 'The axiom-report negative control failed.' }
Assert-AxiomPolicy "'verification_positive_control' depends on axioms: [propext, Classical.choice, Quot.sound]"

$clock = [Diagnostics.Stopwatch]::StartNew()
$wholeProject = !$PSBoundParameters.ContainsKey('Modules')
if ($wholeProject) {
    $Modules = @('Audit','General.Theorem','General.Regression')
    foreach ($dir in @('General','Paired')) {
        $moduleDir = Get-Item -LiteralPath (Join-Path $PSScriptRoot $dir)
        if (!$moduleDir.PSIsContainer -or ($moduleDir.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
            throw "Expected a regular module directory: $dir"
        }
        $Modules += @(Get-ChildItem -LiteralPath $moduleDir.FullName -File -Filter '*.lean' |
            Sort-Object Name | ForEach-Object { "$dir.$($_.BaseName)" } |
            Where-Object { $_ -cnotin @('General.Theorem','General.Regression') })
    }
}
if ($null -eq $Modules -or $Modules.Count -eq 0) { throw 'Give at least one project module.' }

$argsToBuild = @{ Clean = $true; Modules = $Modules; ValidateOnly = $ValidateOnly }
if ($LeanBootstrap) { $argsToBuild.LeanBootstrap = $LeanBootstrap }
$log = @(& (Join-Path $PSScriptRoot 'dev.ps1') @argsToBuild | ForEach-Object { $_ -split '\r?\n' })
foreach ($line in $log) { $line }
if ($ValidateOnly) { return }
if (!($log -match '^Lean \(version 4\.14\.0(?:,|\))')) {
    throw 'Did not find the expected toolchain.'
}
$moduleLines = @($log | Where-Object { $_ -cmatch '^OK [\w.]+, peak \d+ MiB$' })
foreach ($mod in $Modules) {
    if (!($moduleLines -cmatch ('^OK ' + [regex]::Escape($mod) + ', peak \d+ MiB$'))) {
        throw "Expected clean kernel-check completion is missing: $mod"
    }
}

$audits = @($log | Where-Object { $_ -match 'depends on axioms:|does not depend on any axioms' })
foreach ($line in $audits) { Assert-AxiomPolicy $line }
if ($wholeProject -or $Modules -ccontains 'Audit') {
    foreach ($name in @(
        'General.graph_holroydTalbot',
        'General.minimumRank_exact',
        'General.graph_leaf_star_attains',
        'General.InternalErasure.internal_stage'
    )) {
        if (!($audits -cmatch ("^'" + [regex]::Escape($name) + "' "))) {
            throw "Expected proof audit is missing: $name"
        }
    }
}

function Resolve-Python {
    if ($PythonExecutable) {
        $entry = Get-Item -LiteralPath $PythonExecutable
        if ($entry.PSIsContainer -or $entry.Extension -ine '.exe') {
            throw 'Pass an installed Python executable via -PythonExecutable.'
        }
        return $entry.FullName
    }
    $fromPath = Get-Command python.exe -All -CommandType Application -ErrorAction SilentlyContinue |
        Where-Object { $_.Source -notmatch '[\\/](?:PyManager|WindowsApps)[\\/]' } |
        Select-Object -First 1
    if ($fromPath) { return $fromPath.Source }
    $apps = [Environment]::GetFolderPath('LocalApplicationData')
    if ($apps) {
        $base = Join-Path $apps 'Python'
        if (Test-Path -LiteralPath $base -PathType Container) {
            $entry = Get-ChildItem -LiteralPath $base -Directory -Filter 'pythoncore-*' |
                Where-Object { $_.Name -match '^pythoncore-\d+\.\d+(?:-\d+)?$' } |
                Sort-Object -Property @{ Expression = { [version]($_.Name -replace '^pythoncore-','' -replace '-\d+$','') } } -Descending |
                ForEach-Object { Join-Path $_.FullName 'python.exe' } |
                Where-Object { Test-Path -LiteralPath $_ -PathType Leaf } |
                Select-Object -First 1
            if ($entry) { return $entry }
        }
    }
    throw 'Pass -PythonExecutable with the path to an installed Python interpreter.'
}

$enumeration = !$SkipEnumeration -and ($wholeProject -or $CheckEnumeration -or $TargetedOnly)
$enumPeak = 0
if ($enumeration) {
    $python = Resolve-Python
    $small = Join-Path $PSScriptRoot 'verify-small.py'
    if (!(Test-Path -LiteralPath $small -PathType Leaf)) { throw 'Missing independent finite verifier.' }
    $modes = if ($TargetedOnly) { @('targeted') } else { @('ordinary','targeted') }
    $mutex = [Threading.Mutex]::new($false, 'Global\Depth5LeanBuild')
    $lock = $false
    try {
        try { $lock = $mutex.WaitOne([TimeSpan]::FromMinutes(10)) }
        catch [Threading.AbandonedMutexException] { $lock = $true }
        if (!$lock) { throw 'No serial verification slot became available.' }
        foreach ($mode in $modes) {
            if ([GeneralSpidersVerification.ProcessLimit]::AvailableMiB() -lt 700) {
                throw 'At least 700 MiB free RAM is required for independent checks.'
            }
            $argv = @('-B','-I',$small)
            if ($mode -eq 'targeted') { $argv += '--targeted-only' }
            $result = [GeneralSpidersVerification.ProcessLimit]::Run($python, $argv, $PSScriptRoot, 448, 600)
            if ($result.Output) { Write-Output $result.Output.TrimEnd() }
            if ($result.Error) { Write-Output $result.Error.TrimEnd() }
            if ($result.ExitCode -ne 0) { throw "Independent $mode graph checks failed (exit $($result.ExitCode))." }
            $sentinel = if ($mode -eq 'targeted') {
                'All requested targeted capacity/weight checks passed.'
            } else {
                'All requested finite checks passed (no exact search was capped).'
            }
            if (!$result.Output.Contains($sentinel)) {
                throw "Independent $mode graph checks did not produce the expected completion marker."
            }
            $enumPeak = [Math]::Max([int]$enumPeak,[int]$result.PeakMiB)
        }
    } finally {
        if ($lock) { $mutex.ReleaseMutex() }
        $mutex.Dispose()
    }
}

$clock.Stop()
$peak = $moduleLines | ForEach-Object { if ($_ -cmatch 'peak (\d+) MiB') { [int]$Matches[1] } } |
    Measure-Object -Maximum
$scope = if (!$wholeProject) { 'module-only' } elseif (!$enumeration) {
    'proof-only'
} elseif ($TargetedOnly) { 'proof and targeted instances only' } else { 'full' }
$extra = if ($enumeration) { ", Python peak $enumPeak MiB" } else { ', enumeration skipped' }
"PASS ($scope): $($moduleLines.Count) clean modules, $($audits.Count) axiom reports, " +
    "Lean peak $($peak.Maximum) MiB$extra, $([Math]::Round($clock.Elapsed.TotalSeconds,1)) seconds."
