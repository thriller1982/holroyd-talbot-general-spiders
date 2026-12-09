#!/usr/bin/env python3
"""Independent finite checks for the arbitrary-arm spider star bound."""

import argparse
from collections import Counter


def require(condition, subject, *detail):
    if not condition:
        raise RuntimeError(f"{subject}: {detail!r}")


def arm_shapes(budget, smallest=1, prefix=()):
    if prefix:
        yield prefix
    for length in range(smallest, budget + 1):
        yield from arm_shapes(budget - length, length, (*prefix, length))


def spider(lengths):
    arms = []
    adjacency = [0] * (1 + sum(lengths))
    current = 1
    for length in lengths:
        arm = tuple(range(current, current + length))
        current += length
        arms.append(arm)
        for a, b in zip((0, *arm), arm):
            adjacency[a] |= 1 << b
            adjacency[b] |= 1 << a
    return arms, tuple(adjacency)


def independent_sets(adjacency):
    n = len(adjacency)
    full = (1 << n) - 1
    ranks = [[] for _ in range(n + 1)]
    mu = n

    def visit(i, selected, blocked, rank):
        nonlocal mu
        if i == n:
            ranks[rank].append(selected)
            if (selected | blocked) == full:
                mu = min(mu, rank)
            return
        visit(i + 1, selected, blocked, rank)
        if not (blocked >> i) & 1:
            visit(i + 1, selected | (1 << i), blocked | adjacency[i], rank + 1)

    visit(0, 0, 0, 0)
    return ranks, mu


def maximum_intersecting(objects, n, known_star, node_limit):
    # A clique of the intersection graph is precisely an intersecting family.
    occurrences = [0] * n
    for j, member in enumerate(objects):
        left = member
        while left:
            bit = left & -left
            occurrences[bit.bit_length() - 1] |= 1 << j
            left ^= bit

    neighbours = []
    for j, member in enumerate(objects):
        adjacent = 0
        left = member
        while left:
            bit = left & -left
            adjacent |= occurrences[bit.bit_length() - 1]
            left ^= bit
        neighbours.append(adjacent & ~(1 << j))

    best = known_star
    nodes = 0

    def search(candidates, size):
        nonlocal best, nodes
        nodes += 1
        if nodes > node_limit:
            raise RuntimeError("exact clique search exceeded node limit; nothing certified")
        if not candidates:
            best = max(best, size)
            return
        order, bound = [], []
        left, color = candidates, 0
        # Each color class is independent, so a clique uses at most one per color.
        while left:
            color += 1
            color_class = left
            while color_class:
                bit = color_class & -color_class
                j = bit.bit_length() - 1
                order.append(j)
                bound.append(color)
                left ^= bit
                color_class = (color_class ^ bit) & ~neighbours[j]
        for j, colors in zip(reversed(order), reversed(bound)):
            if size + colors <= best:
                break
            search(candidates & neighbours[j], size + 1)
            candidates ^= 1 << j

    search((1 << len(objects)) - 1, 0)
    return best, nodes


def endpoints(arms):
    # Entries (uncentred actual vertex, centred actual vertex, is_leaf).
    return [
        label
        for arm in arms
        for label in (
            ((arm[0], arm[1], False), (arm[-1], arm[-1], True))
            if len(arm) >= 3
            else ((arm[-1], arm[-1], True),)
        )
    ]


def traces_for(sets, labels):
    return [
        sum(1 << i for i, label in enumerate(labels) if (a >> label[a & 1]) & 1)
        for a in sets
    ]


def verify_traces(objects, arms, z, lengths, rank, max_labels, stats):
    labels = endpoints(arms)
    if len(labels) > max_labels:
        return
    all_traces = traces_for(objects, labels)
    leaves = sum(1 << i for i, label in enumerate(labels) if label[2])
    zbit = next(1 << i for i, label in enumerate(labels) if label[0] == z and label[2])

    for kept in range(1, 1 << len(labels)):
        weights = Counter(trace & kept for trace in all_traces)
        for p, count in weights.items():
            entries = p
            while entries:
                y = entries & -entries
                entries ^= y
                if p.bit_count() >= 2:
                    require(
                        count <= weights[p ^ y],
                        "endpoint deletion decreases weight",
                        lengths, rank, kept, p, y, count, weights[p ^ y],
                    )
                    stats["endpoint_deletions"] += 1
                    if rank > len(arms):
                        stats["endpoint_deletions_above_arm_count"] += 1
                if kept & ~leaves == 0 and kept & zbit and not p & zbit:
                    require(
                        count <= weights[(p ^ y) | zbit],
                        "leaf exchange decreases weight",
                        lengths, rank, kept, p, y, count,
                        weights[(p ^ y) | zbit],
                    )
                    stats["leaf_exchanges"] += 1


def available_uncentred(s, adjacency):
    covered = 1 | s
    scan = s
    while scan:
        bit = scan & -scan
        covered |= adjacency[bit.bit_length() - 1]
        scan ^= bit
    return len(adjacency) - covered.bit_count()


def verify(lengths, limits, stats):
    arms, adjacency = spider(lengths)
    ranks, mu = independent_sets(adjacency)
    nums = Counter(length % 3 for length in lengths)
    u = sum((length + 1) // 3 for length in lengths)
    L = sum(length - length // 3 for length in lengths)
    expected_mu = min(
        1 + u,
        sum((length + 2) // 3 for length in lengths)
        + int(nums[0] == len(lengths)),
    )
    require(mu == expected_mu, "minimum maximal independent size", lengths, mu, expected_mu)
    stats["shapes"] += 1
    odd = [length for length in lengths if length % 2]
    selected_length = min(odd) if odd else max(lengths)
    z = arms[lengths.index(selected_length)][-1]

    for r in range(1, mu // 2 + 1):
        stats["ranks"] += 1
        stats["critical_ranks"] += int(2 * r == mu)
        stats["ranks_above_arm_count"] += int(r > len(lengths))
        stats["mixed_ranks_above_arm_count"] += int(r > len(lengths) and lengths[0] != lengths[-1])
        stats["largest_rank"] = max(stats["largest_rank"], r)
        require(L >= 4 * r - 2, "global capacity bound", lengths, r, L)
        if nums[0] != len(lengths):
            require(L >= 4 * r - 1, "sharpened global bound", lengths, r, L)
        for D in ranks[r - 1]:
            if D & 1:
                continue
            available = available_uncentred(D, adjacency)
            require(available >= L - 2 * (r - 1), "addable-point count", lengths, r, D)
            stats["capacity_cases"] += 1
            if r >= 2 and 2 * r == mu and nums[0] == len(lengths):
                require(available >= 2 * r + 1, "all-mod-3 tight improvement", lengths, r, D)
                stats["all_mod3_critical_capacity_cases"] += 1

        objects = ranks[r]
        all_stars = [sum((s >> i) & 1 for s in objects) for i in range(len(adjacency))]
        require(all_stars[z] == max(all_stars), "designated leaf is not a largest star",
                lengths, r, z, all_stars)
        best, nodes = maximum_intersecting(objects, len(adjacency), all_stars[z], limits.clique_nodes)
        require(best == all_stars[z], "non-star exceeds designated leaf", lengths, r, best, all_stars[z])
        stats["clique_nodes"] += nodes
        stats["largest_rank_family"] = max(stats["largest_rank_family"], len(objects))
        verify_traces(objects, arms, z, lengths, r, limits.trace_max_labels, stats)


def targeted_checks():
    # The larger fixtures test capacities and trace weights at r > number of
    # arms, not the exact intersecting optimum. Two are all multiples of 3.
    for lengths, expected_mu in (((3, 12), 6), ((4, 6, 12), 8),
                                 ((6, 6, 9), 8), ((3, 6, 12), 8)):
        arms, adjacency = spider(lengths)
        ranks, mu = independent_sets(adjacency)
        r = mu // 2
        require(mu == expected_mu and r > len(lengths), "high-rank fixture", lengths, mu, r)
        odd_arms = [i for i, length in enumerate(lengths) if length % 2]
        leaf_arm = min(odd_arms, key=lambda i: lengths[i]) if odd_arms else lengths.index(max(lengths))
        z = arms[leaf_arm][-1]
        stars = [sum((s >> i) & 1 for s in ranks[r]) for i in range(len(adjacency))]
        require(stars[z] == max(stars), "high-rank leaf star", lengths, r, stars)
        stats = Counter()
        verify_traces(ranks[r], arms, z, lengths, r, 7, stats)
        capacity = min(available_uncentred(D, adjacency) for D in ranks[r - 1] if not (D & 1))
        require(capacity >= 2 * r + 1, "targeted high-rank capacity", lengths, r, capacity)
        print(f"{lengths}: mu={mu}, rank={r}, min capacity={capacity}, "
              f"endpoint deletions={stats['endpoint_deletions']}, leaf exchanges={stats['leaf_exchanges']}")
        if lengths == (4, 6, 12):
            uncentred = [s for s in ranks[r] if not (s & 1)]
            weights = Counter(traces_for(uncentred, endpoints(arms)))
            singleton_weights = sorted(count for trace, count in weights.items()
                                       if trace.bit_count() == 1)
            require(singleton_weights == [308, 308, 308, 308, 309, 309],
                    "unequal-weight layer sanity check", singleton_weights)
            print("uncentred singleton endpoint trace weights:", singleton_weights)
    print("All requested targeted capacity/weight checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-arm-total", type=int, default=13, choices=range(1, 19), metavar="N",
                        help="sum of non-centre vertices, at most 18 (default: 13)")
    parser.add_argument("--trace-max-labels", type=int, default=7, choices=range(0, 9), metavar="N",
                        help="exhaust trace deletion/exchange when at most N labels (default: 7)")
    parser.add_argument("--clique-nodes", type=int, default=1_000_000, metavar="N",
                        help="fail if an exact clique search exceeds N branch nodes")
    parser.add_argument("--targeted-only", action="store_true",
                        help="check the four larger high-rank fixtures, without clique search")
    limits = parser.parse_args()
    if limits.targeted_only:
        targeted_checks()
        return
    if limits.clique_nodes < 1:
        parser.error("--clique-nodes must be positive")
    stats = dict.fromkeys((
        "shapes", "ranks", "critical_ranks", "ranks_above_arm_count",
        "mixed_ranks_above_arm_count", "largest_rank", "capacity_cases",
        "all_mod3_critical_capacity_cases", "clique_nodes", "largest_rank_family",
        "endpoint_deletions", "endpoint_deletions_above_arm_count", "leaf_exchanges",
    ), 0)
    for lengths in arm_shapes(limits.max_arm_total):
        verify(lengths, limits, stats)
    for name, value in stats.items():
        print(f"{name}: {value}")
    print("All requested finite checks passed (no exact search was capped).")


if __name__ == "__main__":
    main()
