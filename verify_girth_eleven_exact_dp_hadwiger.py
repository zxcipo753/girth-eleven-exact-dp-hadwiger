#!/usr/bin/env python3
"""Exact density certificates and finite graph checks for the accompanying paper.

Requires Python 3.8 or later. All comparisons use integers or fractions.
"""

import argparse
import json
import os
import sys
from collections import deque
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt
from pathlib import Path
from tempfile import NamedTemporaryFile


CERTIFICATES = """
11 34 S16/7 S24/15 S28/20 S36/30
12 38 S15/7 S23/16 S27/21 S35/31
13 41 S15/8 S23/17 S26/22 S34/33
14 44 S14/8 S21/17 S26/24 S33/35
15 48 S14/8 S21/18 S25/24 S32/36
16 51 S13/8 S20/18 S24/25 S31/37
18 59 B75/80/24 S20/19 S23/25 S30/38
20 66 B75/80/22 S19/21 S22/27 S28/40
22 73 B75/85/20 S18/22 S21/28 S27/42
24 81 B75/85/20 S17/22 S20/30 S26/45
26 89 B75/85/19 S16/23 S19/31 S25/47
28 97 B75/85/18 S16/25 S19/33 S24/49
30 107 B75/85/18 S15/25 S18/34 S23/50
32 115 B67/85/17 S15/27 S17/34 S22/51
33 119 B67/85/16 S14/27 S17/36 S22/54
34 125 B67/85/16 S14/27 S16/35 S22/56
36 133 B67/85/16 B67/85/24 S16/36 S21/55
39 143 B67/85/15 B67/85/24 S16/39 S21/59
42 155 B67/85/15 B67/85/23 S15/39 S20/60
46 169 B67/85/14 B67/85/23 S15/42 S19/61
50 185 B67/85/14 B67/85/22 S14/43 S18/64
55 204 B67/85/13 B67/90/20 S13/43 S17/64
60 223 B67/85/13 B67/90/20 S13/48 S15/63
65 243 B67/90/12 B67/90/19 B67/90/24 S14/64
73 274 B67/90/11 B67/90/19 B67/90/24 S13/64
82 307 B67/90/11 B67/90/18 B67/90/23 S12/64
92 349 B67/90/10 B67/90/17 B60/90/21 S11/64
104 395 B67/90/10 B60/90/15 B60/90/20 S10/64
117 447 B60/90/9 B60/90/15 B60/90/19 S9/64
132 507 B60/90/8 B60/90/14 B60/90/18 S8/64
148 575 B60/90/8 B60/90/13 B60/90/18 S7/64
166 647 B60/90/8 B60/90/13 B60/92/16 S6/64
187 740 B60/90/7 B60/92/12 B60/92/16 B60/92/26
210 840 B60/92/7 B60/92/11 B60/92/15 B60/92/24
248 1020 B60/92/6 B60/92/11 B60/92/15 B60/92/24
293 1225 B60/92/6 B60/92/10 B60/92/14 B60/95/22
382 1604 B60/92/6 B60/92/10 B60/95/13 B60/95/22
574 2420 B60/95/5 B60/95/9 B60/95/12 B60/95/21
1035 4446 B60/95/5 B60/95/8 B60/95/11 B60/95/19
1864 8306 B60/95/4 B60/95/6 B60/95/9 B60/95/15
3357 15752 B60/95/3 B60/95/5 B60/95/7 B60/95/12
6044 28647 B60/95/2 B60/95/4 B60/95/5 B60/95/9
10881 52625 B60/95/2 B60/95/3 B60/95/4 B60/95/7
19587 98479 B60/95/1 B60/95/2 B60/95/3 B60/95/5
32767 171276 B60/95/1 B60/95/2 B60/95/2 B60/95/4
"""
GENERAL_ENDS = (
    351, 420, 499, 590, 696, 818, 957, 1113, 1277,
    1462, 1652, 1847, 2047, 2255, 2446, 2626, 2805, 2994,
    3196, 3407, 3628, 3860, 4104, 4359, 4625, 4901, 5189,
    5486, 5793, 6110, 6435, 6770, 7113, 7461, 7817, 8176,
    8539, 8901, 9267, 9630, 9995, 10000,
)
COLUMNS = ((1, Q(8)), (2, Q(35, 4)), (3, Q(37, 4)), (6, Q(99, 10)))


def require(condition, explanation):
    if not condition:
        raise AssertionError(explanation)


def ceil_ratio(a, b):
    return -(-a // b)


def packet_bin(target, lo, hi, degree):
    """Apply the packet lemma with absent-edge probabilities bounded across a bin."""
    max_size = min(12, lo // (target + 1))
    nonneighbours = hi - 1 - degree
    nums = [1, 1]
    dens = [1, 1]
    for j in range(1, 2 * max_size):
        numerator, denominator = nums[-1], dens[-1]
        if nonneighbours < hi - j:
            numerator *= nonneighbours
            denominator *= hi - j
        nums.append(numerator)
        dens.append(denominator)

    for size in range(1, max_size + 1):
        gden = dens[size]
        gnum = gden - (2 ** (size - 1) - 1) * nums[size]
        if gnum <= 0:
            continue
        pnum, pden = nums[2 * size], dens[2 * size]
        count = lo // size
        if pnum:
            count = min(count, 1 + gnum * pden // (gden * pnum))
        difference = 2 * count * gnum * pden - count * (count - 1) * pnum * gden
        if count >= 2 and difference > 2 * target * gden * pden:
            return True
    return False


def host_alternatives(k):
    return (
        (53 * k // 20, 2 * k),
        (2 * k + 1, ceil_ratio(43 * k, 33)),
        (3 * k // 2, k),
        (47 * k // 20, ceil_ratio(3 * k, 2)),
    )


def density_certificate(target, k):
    require(k > target, ("clique alternative", target, k))
    step = max(1, k // 64)
    bins = 0
    for order, degree in host_alternatives(k):
        for lo in range(degree + 1, order + 1, step):
            hi = min(order, lo + step - 1)
            require(packet_bin(target, lo, hi, degree),
                    ("density bin failed", target, k, lo, hi, degree))
            bins += 1
    return bins


def shore_value(d, s, p, cutoff):
    # Subtract the small lower tail using integers over one denominator.
    a, scale = p.numerator, p.denominator
    b = scale - a
    common = scale ** d
    term = b ** d
    tail = -term
    for j in range(1, min(cutoff, d + 1)):
        term = term * (d - j + 1) * a // (j * b)
        tail += (j - 1) * term
    gain = d * p - 1 - Q(tail, common)
    untouched = (1 - Q(2, cutoff)) ** s
    efficiency = Q(cutoff, 2 * s) * (1 - untouched)
    return 2 * (1 - p) * efficiency * gain / p + p * d * untouched


def blue_value(d, s, cap, gamma, alpha, p):
    delta = max(d, gamma * s * cap)
    leakage = delta / (delta - Q(s * cap, 2))
    level = alpha * d
    weight = d - leakage - 2 * level * leakage / (d - level)
    pl = p * level
    root = Q(isqrt((10 ** 12 * pl.numerator) // pl.denominator), 10 ** 6)
    failure = 1 / level + 1 / (2 * root)
    distinct = max(0, 1 - 2 * failure - s / pl ** 2)
    multiplicity = 1 + 2 * (s - 1) / pl + s * delta / pl ** 2
    return max(0, weight) * (1 - p) ** 2 * distinct / (p * multiplicity)


def absent_tree(n, b, size):
    probability = Q(1)
    for i in range(1, size):
        probability *= min(1, Q(b, n - i))
    return probability


def peeled_clique_lower(n, b):
    chosen = best = 0
    while n > 0:
        base = 9 if n >= 9 and n * (n - 1 - b) > 14 * n - 54 else 1
        best = max(best, chosen + base)
        cost = n
        for a in range(1, min(12, n) + 1):
            if a > 1 and n <= 2 * b:
                break
            uncovered = Q(n * (comb(b, a) if a <= b else 0), comb(n, a))
            connections = min(a - 1, (2 ** (a - 1) - 1) * absent_tree(n, b, a))
            loss = a + uncovered + connections
            cost = min(cost, loss.numerator // loss.denominator)
        if cost >= n:
            break
        n -= cost
        chosen += 1
    return best


def refined_density(target, k):
    require(k > target, ("refined clique alternative", target, k))
    orders = peeled = 0
    for order, degree in host_alternatives(k):
        for n in range(degree + 1, order + 1):
            orders += 1
            if not packet_bin(target, n, n, degree):
                peeled += 1
                require(peeled_clique_lower(n, n - 1 - degree) > target,
                        ("peeling failed", target, k, n, degree))
    return {"H": target, "k": k, "host_orders": orders, "peeling_checks": peeled}


def mixed_value(d, cap, gamma, alpha, p, girth):
    delta = max(d, gamma * cap)
    leakage = delta / (delta - Q(cap, 2))
    level = alpha * d
    weight = d - leakage - 2 * level * leakage / (d - level)
    pl = p * level
    root = Q(isqrt(10 ** 12 * pl.numerator // pl.denominator), 10 ** 6)
    red_failure = (1 - p / 2) / (2 * root)
    require(weight > 0 and red_failure < 1, "mixed estimate hypotheses")
    blue_failure = 1 / level + red_failure
    red_blue = 2 * (1 - p) * max(0, weight * (1 - red_failure) - 1 / p)
    distinct = 1 - 2 * blue_failure
    unused = max(0, 1 - 2 / pl)
    clean = unused if girth < 6 else 1
    red_red = p * max(0, d - leakage)
    if girth < 5:
        distinct -= 1 / (p * level ** 2) + 2 / level
        red_red *= unused
    blue_blue = max(0, weight) * (1 - p) ** 2 * max(0, distinct) * clean
    blue_blue /= p * (1 + delta / pl ** 2)
    return red_red + red_blue + blue_blue


def check_girth_bounds():
    refined = {11: 29, 12: 31, 13: 37}
    refined_counts = [refined_density(h, k) for h, k in sorted(refined.items())]
    caps = {3: 4, 4: 8, 5: 14, 6: 14, 7: 14, 8: 14, 9: 28, 10: 56}
    lo = 11
    comparisons = 0
    for line in CERTIFICATES.strip().splitlines():
        end, k, first, *_ = line.split()
        end, k = int(end), int(k)
        cap = 4 * refined.get(end, k)
        if lo < 31:
            gamma, alpha, p = Q(1), Q(3, 4), Q(9, 50)
        else:
            require(first.startswith("B"), ("mixed parameters", lo))
            i, j, t = (int(e) for e in first[1:].split("/"))
            gamma, alpha, p = Q(i, 100), Q(j, 100), Q(t, 200)
        for c, girth in ((Q(19, 3), 3), (Q(31, 5), 5), (Q(6), 6)):
            d = ceil_ratio(c.numerator * lo, c.denominator) - 1
            require(mixed_value(d, cap, gamma, alpha, p, girth) > cap,
                    ("mixed contraction", lo, end, c))
            comparisons += 1
        for h in range(lo, min(31, end) + 1):
            caps[h] = cap
        lo = end + 1
    for h in range(3, 32):
        p = Q(1, 4) if h <= 8 else Q(1, 8)
        require(2 * h - 2 > (caps[h] - 2) * (p + (1 - p) ** (2 * h + 1)),
                ("girth seven", h))
    for h in range(3, 9):
        p = Q(1, 4) if h <= 4 else Q(1, 6)
        require(h - 2 > (caps[h] - 2) * (p + (1 - p) ** (1 + h * h)),
                ("girth eleven", h))
    for h in range(9, 13):
        cap = 14 * 2 ** (h - 8)
        require(h - 2 > (cap - 2) * (Q(1, 30) + Q(29, 30) ** (1 + h * h)),
                ("girth eleven, doubled cap", h))
    for r, ratio in ((25, Q(1, 4)), (33, Q(37, 100))):
        require(r * (1 - 3 * ratio ** 2) - comb(r, 2) * ratio ** 5 > 13,
                ("girth eleven, host of a fourteen-branch model", r))
    require(11 > 298 * (Q(3, 100) + Q(97, 100) ** 170), "girth eleven at H=13")
    require(sum(Q(14, 3) ** j / factorial(j) for j in range(16)) > 105,
            "girth eleven, uncovered vertices")
    require(Q(7477, 1000) * 15 + Q(19, 8) * comb(15, 2) < 2 + Q(15, 7) * 14 * 12,
            "girth eleven, analytic tail at H=14")
    require(Q(11, 12) ** 65 < Q(1, 150), "girth seven, tail")
    require(comparisons == 135, "mixed witness count")
    return comparisons, refined_counts


def check_certificates():
    lo = 11
    bins = witnesses = 0
    for line in CERTIFICATES.strip().splitlines():
        end, k, *codes = line.split()
        end, k = int(end), int(k)
        require(lo <= end and len(codes) == len(COLUMNS), ("interval", line))
        bins += density_certificate(end, k)
        require(4 * k < 40 * lo, ("fallback cap", lo, end))
        if lo <= 293:
            require(end <= 293 and 4 * k < 20 * lo, ("general cap", lo, end))
        for (s, coefficient), code in zip(COLUMNS, codes):
            d = ceil_ratio(coefficient.numerator * lo, coefficient.denominator) - 1
            args = [int(entry) for entry in code[1:].split("/")]
            if code.startswith("S"):
                i, b = args
                value = shore_value(d, s, Q(i, 100), b)
            else:
                require(code.startswith("B"), ("unknown witness", code))
                i, j, t = args
                value = blue_value(d, s, 4 * k, Q(i, 100), Q(j, 100), Q(t, 200))
            require(value > 4 * k, ("contraction failed", lo, end, k, s, code))
            witnesses += 1
        lo = end + 1
    require(lo == 32768, "codegree intervals incomplete")
    bins_a = bins
    lo = 294
    for end in GENERAL_ENDS:
        require(lo <= end, ("general interval", lo, end))
        bins += density_certificate(end, 5 * lo - 1)
        lo = end + 1
    require(lo == 10001, "general intervals incomplete")

    require(Q(72, 100) ** 7 < Q(101, 1000), "disconnected tail")
    require(2 ** 17 * Q(36, 100) ** 15 < Q(3, 100), "noncontact tail")
    require(2 * Q(36, 100) ** 2 < 1 and Q(9, 8) ** 3 < 2, "dyadic ratios")
    require(64 ** 3 < Q(283, 100) ** 2 * 32768, "density tail constant")
    require(Q(99, 100) * Q(15, 16) ** 2 * Q(897, 1000) / Q(202, 100) > Q(1, 3),
            "contraction tail constant")
    require(3 * Q(283, 100) < Q(4 * 49, 15)
            and 6 * Q(283, 100) < Q(4 * 81, 15), "four tail columns")
    require(32 ** 2 * 640 ** 3 < 2 ** 80, "arbitrary-codegree tail")
    require(len(CERTIFICATES.splitlines()[1:]) == 45 and len(GENERAL_ENDS) == 42, "interval counts")
    require(bins == 16043 and witnesses == 180, "coverage totals")
    return bins_a, bins - bins_a, witnesses


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def count(mask):
    return bin(mask).count("1")


def graph(n, edges):
    adj = [0] * n
    for a, b in edges:
        if a == b:
            raise ValueError("loop")
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return tuple(adj)


def edge_list(adj):
    return [(u, v) for u, row in enumerate(adj) for v in bits(row) if u < v]


def full(adj):
    return (1 << len(adj)) - 1


def neighbours(adj, mask):
    result = 0
    for v in bits(mask):
        result |= adj[v]
    return result


def component(adj, allowed, v):
    seen = 0
    fresh = 1 << v
    while fresh:
        seen |= fresh
        fresh = neighbours(adj, fresh) & allowed & ~seen
    return seen


def connected(adj, mask):
    return bool(mask) and component(adj, mask, (mask & -mask).bit_length() - 1) == mask


def quotient(adj, blocks):
    rows = []
    for i, part in enumerate(blocks):
        boundary = neighbours(adj, part)
        rows.append(sum(1 << j for j, other in enumerate(blocks)
                        if j != i and boundary & other))
    return tuple(rows)


def without_edge(adj, u, v):
    altered = list(adj)
    altered[u] &= ~(1 << v)
    altered[v] &= ~(1 << u)
    return tuple(altered)


def triangle_free(adj):
    return all(not (adj[u] & adj[v]) for u, v in edge_list(adj))


@lru_cache(maxsize=4096)
def profile(adj):
    """Exact chromatic numbers of all induced subsets, for tiny graphs."""
    order = 1 << len(adj)
    values = [0] * order
    independent = [True] * order
    for mask in range(1, order):
        first = mask & -mask
        rest = mask ^ first
        v = first.bit_length() - 1
        independent[mask] = independent[rest] and not (adj[v] & rest)
        if independent[mask]:
            values[mask] = 1
            continue
        best = 1 + values[rest]
        add = rest
        while add:
            block = first | add
            if independent[block]:
                best = min(best, 1 + values[mask ^ block])
            add = (add - 1) & rest
        values[mask] = best
    return tuple(values)


def cycles(adj, cutoff):
    """Simple unoriented cycles with unique start and direction."""
    def extend(path, used):
        tail = path[-1]
        if len(path) >= 3 and adj[tail] & (1 << path[0]) and path[1] < tail:
            yield tuple(path)
        if len(path) == cutoff:
            return
        for w in bits(adj[tail] & ~used):
            if w > path[0]:
                yield from extend(path + [w], used | (1 << w))

    for start in range(len(adj)):
        yield from extend([start], 1 << start)


def colouring(adj, palette, allowed=None):
    """Try the first unused color to break permutation symmetry."""
    allowed = full(adj) if allowed is None else allowed
    colour = [-1] * len(adj)
    classes = [0] * palette

    def extend(remaining, used):
        if not remaining:
            return True
        chosen, choices, score = -1, 0, (-1, -1)
        for v in bits(remaining):
            forbidden = sum(1 << c for c in range(used) if classes[c] & adj[v])
            available = ((1 << min(palette, used + 1)) - 1) & ~forbidden
            if not available:
                return False
            candidate = (count(forbidden), count(adj[v] & remaining))
            if candidate > score:
                chosen, choices, score = v, available, candidate
        bit = 1 << chosen
        for c in bits(choices):
            classes[c] |= bit
            colour[chosen] = c
            if extend(remaining ^ bit, max(used, c + 1)):
                return True
            colour[chosen] = -1
            classes[c] ^= bit
        return False

    return tuple(colour) if extend(allowed, 0) else None


def mycielski(adj):
    n = len(adj)
    edges = edge_list(adj)
    lifted = [(v, n + u) for u in range(n) for v in bits(adj[u])]
    return graph(2 * n + 1, edges + lifted + [(n + v, 2 * n) for v in range(n)])


def rank_gf2(vectors):
    pivots = {}
    for row in vectors:
        while row:
            lead = row.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = row
                break
            row ^= pivots[lead]
    return len(pivots)


def cycle_vector(cycle, indices):
    result = 0
    for u, v in zip(cycle, cycle[1:] + cycle[:1]):
        result ^= 1 << indices[tuple(sorted((u, v)))]
    return result


def check_odd_models():
    m = 3
    reservoir = [(i, m + j) for i in range(m) for j in range(m) if i != j or i == 0]
    x, z, y = 2 * m, 2 * m + 1, 2 * m + 2
    adj = graph(2 * m + 3, reservoir + [(x, i) for i in range(m)]
                + [(y, m + j) for j in range(m)] + [(x, z), (z, y)])
    indices = {edge: i for i, edge in enumerate(edge_list(adj))}
    odd = [cyc for cyc in cycles(adj, 7) if len(cyc) % 2]
    require(all(z in cyc for cyc in odd), "odd-cycle transversal")
    require(rank_gf2(cycle_vector(cyc, indices) for cyc in odd if len(cyc) <= 5)
            == len(reservoir) == len(indices) - len(adj) + 1, "exact pentagon rank")

    # Every mask on the six optional locations in the three-cell core.
    cells = 3
    terminals = list(range(cells + 1))
    a = list(range(cells + 1, 2 * cells + 1))
    b = list(range(2 * cells + 1, 3 * cells + 1))
    skeleton = [(terminals[0], terminals[-1])]
    for i in range(cells):
        skeleton.append((a[i], b[i]))
        skeleton.extend((u, v) for u in (a[i], b[i]) for v in terminals[i:i + 2])
    free = [(a[i], t) for i in range(cells) for t in terminals if t not in (i, i + 1)]
    for mask in range(1 << len(free)):
        base = graph(3 * cells + 1, skeleton + [free[j] for j in bits(mask)])
        require(colouring(base, 3) is None, ("equality chain", mask))
        require(colouring(base, 4) is not None, ("four colors", mask))
        joined = graph(len(base) + 1, edge_list(base) + [(len(base), v) for v in range(len(base))])
        for t in terminals:
            require(colouring(without_edge(joined, len(base), t), 4) is not None,
                    ("indispensable terminal edge", mask, t))
        for v in range(len(base)):
            require(colouring(base, 3, full(base) ^ (1 << v)) is not None,
                    ("vertex-critical chain", mask, v))

    c5 = graph(5, [(i, (i + 1) % 5) for i in range(5)])
    w = mycielski(mycielski(c5))
    require(len(w) == 23 and len(edge_list(w)) == 71, "twice-iterated Mycielski graph")
    require(triangle_free(w) and colouring(w, 4) is None and colouring(w, 5) is not None,
            "five-chromatic gadget")
    require(set(range(len(w))) == {v for cyc in cycles(w, 5) if len(cyc) == 5 for v in cyc},
            "all Mycielski star centres obstructed")
    for u, v in edge_list(w):
        certificate = colouring(without_edge(w, u, v), 4)
        require(certificate is not None and certificate[u] == certificate[v],
                ("critical gadget edge", u, v))
    for v in range(len(w)):
        require(colouring(w, 4, full(w) ^ (1 << v)) is not None, ("critical gadget vertex", v))

    # Realize the retained seven-cycles with private gadget interiors. Terminal
    # 0 is the distinguished apex; the old xy edge in each W copy is omitted.
    n_old = 1 + len(terminals) + len(a)
    ts = list(range(1, 1 + len(terminals)))
    av = list(range(1 + len(terminals), n_old))
    edges = [(0, v) for v in av] + [(v, t) for v in av for t in ts]
    # Include the full three-cell skeleton and expand every nondirect edge.
    bv = list(range(n_old, n_old + cells))
    new_id, paths = n_old + cells, {}
    other_edges = [(ts[0], ts[-1])] + [(0, b) for b in bv]
    for i, b in enumerate(bv):
        other_edges.extend([(av[i], b), (b, ts[i]), (b, ts[i + 1])])
    for u_old, v_old in other_edges:
        labels = [u_old] + list(range(new_id, new_id + len(w) - 1))
        new_id += len(w) - 1
        edges.extend((labels[u], labels[v]) for u, v in edge_list(w) if (u, v) != (0, 1))
        edges.append((labels[1], v_old))
    for t in ts:
        labels = [0] + list(range(new_id, new_id + len(w) - 1))
        new_id += len(w) - 1
        edges.extend((labels[u], labels[v]) for u, v in edge_list(w) if (u, v) != (0, 1))
        edges.append((labels[1], t))
        paths[t] = [labels[j] for j in (1, 2, 3, 4)]
    gadget_graph = graph(new_id, edges)
    require(triangle_free(gadget_graph), "retained reservoir core has a triangle")
    indices = {edge: i for i, edge in enumerate(edge_list(gadget_graph))}
    vectors = [cycle_vector(tuple([0, v, t] + paths[t]), indices) for v in av for t in ts]
    private = sum(1 << indices[min(v, t), max(v, t)] for v in av for t in ts)
    require(all(count(vector & private) == 1 and count(vector) == 7 for vector in vectors),
            "each seven-cycle has a private edge")
    require(rank_gf2(vectors) == len(av) * len(ts), "private coordinates in seven-cycles")
    return {"chain_masks": 1 << len(free), "gadget_vertices": len(w),
            "gadget_edges": len(edge_list(w)), "expanded_vertices": new_id,
            "private_seven_cycles": len(vectors), "terminal_edge_deletions": 64 * len(ts)}


def check_bipartite_at():
    # Exact coefficients of a small bipartite graph polynomial.
    adj = graph(7, product(range(3), range(3, 7)))
    edges = edge_list(adj)
    coefficients = {}
    for choices in range(1 << len(edges)):
        exponents = [0] * len(adj)
        for i, ends in enumerate(edges):
            exponents[ends[(choices >> i) & 1]] += 1
        key = tuple(exponents)
        coefficients[key] = coefficients.get(key, 0) + (-1) ** count(choices)
    at = 1 + min(max(exp) for exp, coeff in coefficients.items() if coeff)
    density = max(Q(sum(bool(mask & (1 << u)) and bool(mask & (1 << v)) for u, v in edges),
                    count(mask)) for mask in range(1, full(adj) + 1))
    require(at == 1 + ceil_ratio(density.numerator, density.denominator), "bipartite AT")


    require(at == 3 and density == Q(12, 7), "K3,4 values")
    return {"polynomial_selections": 1 << len(edges), "number": at, "density": str(density)}


def check_shore_expectation():
    # Average over every mark and every allowed assignment on tiny inputs.
    outcomes = 0
    expectations = []
    for adj in (cycle_graph(5), graph(6, product(range(3), range(3, 6))),
                graph(5, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 4), (3, 4)])):
        n = len(adj)
        degree = min(map(count, adj))
        s = max(count(adj[u] & adj[v]) for u, v in combinations(range(n), 2))
        for cutoff in (2, 3):
            expected_edges = Q(0)
            for red in range(1 << n):
                roots = list(bits(red))
                candidates = []
                for v in bits(full(adj) & ~red):
                    eligible = tuple(bits(adj[v] & red))
                    if len(eligible) >= cutoff:
                        candidates.append((v, eligible))
                assignments = 1
                for _, eligible in candidates:
                    assignments *= len(eligible)
                total = 0
                for picks in product(*(eligible for _, eligible in candidates)):
                    blocks = {r: 1 << r for r in roots}
                    for (leaf, _), root in zip(candidates, picks):
                        blocks[root] |= 1 << leaf
                    outcomes += 1
                    total += len(edge_list(quotient(adj, list(blocks.values()))))
                expected_edges += Q(total, (1 << n) * assignments)
            lower = shore_value(degree, s, Q(1, 2), cutoff)
            value = 4 * expected_edges / n
            require(value >= lower, ("shore expectation", n, cutoff))
            expectations.append({"vertices": n, "edges": len(edge_list(adj)), "cutoff": cutoff,
                                 "normalized_mean": str(value), "lower_bound": str(lower)})
    return {"mark_assignment_outcomes": outcomes, "comparisons": expectations}



def check_radius_partitions():
    checks = 0
    for radius in (1, 2):
        for n in (4 * radius + 2, 4 * radius + 3):
            adj = graph(n, [(v, (v + 1) % n) for v in range(n)])
            for mark in range(1 << n):
                checks += 1
                roots = list(bits(mark))
                parts = {v: 0 for v in roots}
                for v in range(n):
                    choices = [(min((v - r) % n, (r - v) % n), r) for r in roots]
                    distance, root = min(choices, default=(radius + 1, v))
                    key = root if distance <= radius else v
                    parts[key] = parts.get(key, 0) | (1 << v)
                blocks = list(parts.values())
                require(all(connected(adj, block) for block in blocks),
                        ("radius partition disconnected", radius, n, mark))
                edges = len(edge_list(quotient(adj, blocks)))
                ideal = len(blocks)  # A cycle has as many edges as vertices.
                if n > 4 * radius + 2:
                    require(edges == ideal, ("lossless radius", radius, n, mark))
                boundary_roots = (1 << radius) | (1 << (3 * radius + 1))
                if n == 4 * radius + 2 and mark == boundary_roots:
                    require(edges == ideal - 1, ("radius cutoff example", radius))
    return checks


def cycle_graph(n):
    return graph(n, ((v, (v + 1) % n) for v in range(n)))


def induced(adj, mask):
    return quotient(adj, [1 << u for u in bits(mask)])


@lru_cache(maxsize=4096)
def minor_stats(adj):
    """Exact clique number and average-degree maxima over all minors."""
    n = len(adj)
    if not n:
        return 0, Q(0)
    pairs = edge_list(adj)
    had = n if len(pairs) == comb(n, 2) else 1
    density = Q(2 * len(pairs), n)
    vertices = full(adj)
    children = [induced(adj, vertices ^ (1 << v)) for v in range(n)]
    for u, v in pairs:
        pair = (1 << u) | (1 << v)
        children.append(quotient(adj, [pair] + [1 << w for w in bits(vertices ^ pair)]))
    # Extra edges between surviving branch sets help both objectives.
    for child in children:
        child_had, child_density = minor_stats(child)
        had = max(had, child_had)
        density = max(density, child_density)
    return had, density


@lru_cache(maxsize=6)
def branch_families(n):
    """All unordered families of disjoint sets, allowing unused vertices."""
    if not n:
        return ((),)
    bit = 1 << (n - 1)
    families = []
    for blocks in branch_families(n - 1):
        families.extend((blocks, blocks + (bit,)))
        for i, block in enumerate(blocks):
            families.append(blocks[:i] + (block | bit,) + blocks[i + 1:])
    return tuple(families)


def branch_model_stats(adj):
    """Independently optimize both invariants over the actual branch sets."""
    masks = range(1 << len(adj))
    boundary = [neighbours(adj, mask) for mask in masks]
    usable = [connected(adj, mask) for mask in masks]
    had = numerator = 0
    denominator = 1
    for blocks in branch_families(len(adj)):
        order = len(blocks)
        if not order or not all(usable[block] for block in blocks):
            continue
        edges = sum(bool(boundary[a] & b) for a, b in combinations(blocks, 2))
        if edges == comb(order, 2):
            had = max(had, order)
        if 2 * edges * denominator > numerator * order:
            numerator, denominator = 2 * edges, order
    return had, Q(numerator, denominator)


def distances(adj, start):
    result = [len(adj) + 1] * len(adj)
    result[start] = 0
    queue = deque([start])
    while queue:
        v = queue.popleft()
        for w in bits(adj[v]):
            if result[w] > result[v] + 1:
                result[w] = result[v] + 1
                queue.append(w)
    return result


def forest_witness(adj):
    """Construct fundamental cycles, including the two-tree crossing cycles."""
    centers = []
    distance = {}
    for v in range(len(adj)):
        if all(distance[c][v] >= 3 for c in centers):
            centers.append(v)
            distance[v] = distances(adj, v)
    owner = [min(centers, key=lambda c: (distance[c][v], c)) for v in range(len(adj))]
    indices = {pair: i for i, pair in enumerate(edge_list(adj))}
    parent = {}
    for v, c in enumerate(owner):
        require(distance[c][v] <= 2, "cover radius")
        if c != v:
            parent[v] = next(w for w in bits(adj[v]) if owner[w] == c
                             and distance[c][w] == distance[c][v] - 1)

    def edge_bit(u, v):
        return 1 << indices[min(u, v), max(u, v)]

    def path(v):
        vector = 0
        while v in parent:
            vector ^= edge_bit(v, parent[v])
            v = parent[v]
        return vector

    reps = {}
    private = []
    for u, v in indices:
        if parent.get(u) == v or parent.get(v) == u:
            continue
        vector = edge_bit(u, v) ^ path(u) ^ path(v)
        if owner[u] != owner[v]:
            key = tuple(sorted((owner[u], owner[v])))
            if key not in reps:
                reps[key] = vector
                continue
            vector ^= reps[key]
        private.append((edge_bit(u, v), vector))
    short = {cycle_vector(c, indices) for c in cycles(adj, 10)}
    coordinate_mask = sum(bit for bit, _ in private)
    for bit, vector in private:
        require(vector in short and vector & coordinate_mask == bit, "private simple cycle")
    require(rank_gf2(v for _, v in private) == len(private), "cycle independence")
    require(len(private) == len(indices) - len(adj) + len(centers) - len(reps), "edge count")
    require(len(centers) * (1 + min(map(count, adj))) <= len(adj), "disjoint closed balls")
    return rank_gf2(short), len(private)


@lru_cache(maxsize=2048)
def induced_rank_ratio(adj):
    """Exact s_10 for the labelled domain (order at most five)."""
    n = len(adj)
    if not n:
        return Q(0)
    indices = {pair: i for i, pair in enumerate(edge_list(adj))}
    rank = rank_gf2(cycle_vector(c, indices) for c in cycles(adj, 10))
    components = 0
    remaining = full(adj)
    while remaining:
        remaining ^= component(adj, remaining, next(bits(remaining)))
        components += 1
    require(rank == len(indices) - n + components, "full cycle space through order five")
    ratios = [Q(rank, n)]
    for v in range(n):
        ratios.append(induced_rank_ratio(induced(adj, full(adj) ^ (1 << v))))
    return max(ratios)


def check_graph_domain():
    total = critical = witnesses = deletions = instances = 0
    spectrum = {}
    for n in range(6):
        locations = list(combinations(range(n), 2))
        for mask in range(1 << len(locations)):
            adj = graph(n, (locations[i] for i in bits(mask)))
            total += 1
            labels = profile(adj)
            available = full(adj)
            k = labels[available]
            had, density = minor_stats(adj)
            require((had, density) == branch_model_stats(adj), "branch sets versus minor recursion")
            require(k <= had <= n and density <= max(0, n - 1), "small minor invariants")
            signature = (k, had, density)
            spectrum[signature] = spectrum.get(signature, 0) + 1
            if not n:
                continue
            for u in range(n):
                smaller = available ^ (1 << u)
                if any(u != v and not adj[u] & ~adj[v] for v in range(n)):
                    require(labels[smaller] == k and minor_stats(induced(adj, smaller))[0] <= had,
                            "dominated vertex deletion")
                    deletions += 1
            core = available
            for v in range(n):
                smaller = core & ~(1 << v)
                if labels[smaller] == k:
                    core = smaller
            require(all(labels[core ^ (1 << v)] < k for v in bits(core)), "critical extraction")
            core_graph = induced(adj, core)
            rho, private = cached_forest(core_graph)
            cap = max(Q(2), density)
            require(2 * rho * k >= count(core) * (k * (k - 3) - cap + 2), "critical rank")
            ratio = induced_rank_ratio(adj)
            require(k * (k - 3 - 2 * ratio) <= cap - 2, "induced short-rank inequality")
            instances += 1
            if core == available:
                critical += 1
                witnesses += private
    require((total, critical, instances) == (1100, 17, 1099), "labelled domain")
    for n in (5, 9, 10, 11, 15):
        g = cycle_graph(n)
        require(forest_witness(g)[0] == int(n <= 10), "cycle length cutoff")
        odd = [c for c in cycles(g, 10) if len(c) % 2]
        require(len(odd) == int(n <= 10 and n % 2 == 1), "odd cutoff")
    biclique = graph(9, product(range(4), range(4, 9)))
    require(forest_witness(biclique)[0] == 12 and not any(len(c) % 2 for c in cycles(biclique, 9)),
            "rank of K4,5")
    histogram = [{"chi": k, "h": had, "maximum_minor_average_degree": str(density),
                  "labelled_count": number}
                 for (k, had, density), number in sorted(spectrum.items())]
    return {"labelled_graphs_including_empty": total, "critical_graphs": critical,
            "induced_critical_instances": instances, "critical_private_vectors": witnesses,
            "dominated_vertex_deletions": deletions, "chi_h_density_histogram": histogram}


cached_forest = lru_cache(maxsize=256)(forest_witness)


def check_blowup():
    base = cycle_graph(11)
    blown = graph(33, ((3 * u + a, 3 * v + b) for u, v in edge_list(base)
                       for a, b in product(range(3), repeat=2)))
    active = full(blown)
    for v in range(33):
        if v % 3:
            anchor = v - v % 3
            require(blown[v] & active == blown[anchor] & active, "equal open neighborhoods")
            active ^= 1 << v
    require(induced(blown, active) == base, "blow-up transversal")
    colors = colouring(base, 3)
    require(colors is not None and colouring(base, 2) is None, "odd-cycle coloring")
    require(all(colors[u // 3] != colors[v // 3] for u, v in edge_list(blown)),
            "blow-up coloring extends")
    return {"base_order": 11, "order": 33, "deletions": 22, "chromatic_number": 3}


def degeneracy_order(adj, mask):
    order = []
    degree = 0
    while mask:
        v = min(bits(mask), key=lambda u: count(adj[u] & mask))
        degree = max(degree, count(adj[v] & mask))
        order.append(v)
        mask ^= 1 << v
    return degree, order


def dp_coloring(adj, palette, matchings):
    """Find an independent transversal of a specified full correspondence cover."""
    choices = [-1] * len(adj)

    def extend(v):
        if v == len(adj):
            return True
        forbidden = {matchings[u, v][choices[u]] for u in bits(adj[v]) if u < v}
        for color in range(palette):
            if color not in forbidden:
                choices[v] = color
                if extend(v + 1):
                    return True
        return False

    return extend(0)


def check_greedy_cover(adj, degree, order):
    """Color a full cover in reverse deletion order and check every matching."""
    q = degree + 1
    permutations_by_edge = {}
    for u, v in edge_list(adj):
        permutations_by_edge[u, v] = tuple((color + u + 2 * v) % q for color in range(q))
    colors = {}
    for v in reversed(order):
        possible = set(range(q))
        for u in bits(adj[v]):
            if u not in colors:
                continue
            if u < v:
                forbidden = permutations_by_edge[u, v][colors[u]]
            else:
                forbidden = permutations_by_edge[v, u].index(colors[u])
            possible.discard(forbidden)
        require(possible, "available correspondence color")
        colors[v] = min(possible)
    require(all(matching[colors[u]] != colors[v]
                for (u, v), matching in permutations_by_edge.items()), "valid transversal")


def dp_bounds(adj, ordinary, degeneracy):
    # A partial matching can always be completed on equal-sized lists.
    upper = degeneracy + 1
    if upper > ordinary and all(count(row) == ordinary for row in adj):
        # Two nonadjacent neighbors of v can forbid the same color at v.
        # A spanning tree rooted at v orders all remaining choices greedily.
        for v in range(len(adj)):
            for x, y in combinations(bits(adj[v]), 2):
                remaining = full(adj) ^ (1 << x) ^ (1 << y)
                if not adj[x] & (1 << y) and connected(adj, remaining):
                    upper = ordinary
                    break
            if upper == ordinary:
                break
    if upper > ordinary:
        # Search for an obstructing cover after normalizing spanning-tree edges.
        # A relabeling along the tree makes all of its matchings identities.
        q = upper - 1
        unknown = set(edge_list(adj))
        reached = 1
        for v in sorted(range(len(adj)), key=lambda x: distances(adj, 0)[x]):
            if v:
                u = next(bits(adj[v] & reached))
                unknown.remove((min(u, v), max(u, v)))
                reached |= 1 << v
        chords = sorted(unknown)
        identity = tuple(range(q))
        for perms in product(permutations(range(q)), repeat=len(chords)):
            assignment = dict.fromkeys(edge_list(adj), identity)
            assignment.update(zip(chords, perms))
            if not dp_coloring(adj, q, assignment):
                return upper, "uncolorable cover"
        require(upper == ordinary + 1, "DP lower and upper meet")
        return ordinary, "all normalized covers"
    return upper, "ordinary lower bound and greedy extension"


def paint_game(adj, tokens):
    """Exact finite Lister/Painter minimax with maximal independent responses."""
    @lru_cache(maxsize=None)
    def wins(state):
        live = sum(1 << v for v, t in enumerate(state) if t >= 0)
        if any(t == 0 for t in state):
            return False
        marks = live
        while marks:
            reply = marks
            while reply:
                dominated = neighbours(adj, reply)
                if not reply & dominated and not marks & ~(reply | dominated):
                    tail = tuple(-1 if reply & (1 << v) else t - int(bool(marks & (1 << v)))
                                 for v, t in enumerate(state))
                    if wins(tail):
                        break
                reply = (reply - 1) & marks
            if not reply:
                return False
            marks = (marks - 1) & live
        return True

    return wins((tokens,) * len(adj))


def has_paint_orientation(adj, q):
    """Exhibit an orientation with outdegree < q and a kernel for every marked set."""
    all_vertices = full(adj)
    for ring in cycles(adj, len(adj)):
        if len(ring) % 2:
            continue
        mask = sum(1 << v for v in ring)
        if any(count(adj[v] & mask) != 2 for v in ring):
            continue
        outside = all_vertices ^ mask
        _, order = degeneracy_order(adj, outside)
        outgoing = [0] * len(adj)
        for v in order:
            outside ^= 1 << v
            outgoing[v] = adj[v] & outside
        for i, v in enumerate(ring):
            outgoing[v] = (adj[v] & ~mask) | (1 << ring[(i + 1) % len(ring)])
        if any(count(row) >= q for row in outgoing):
            continue
        for marks in range(1, all_vertices + 1):
            reply = marks
            while reply:
                if (not neighbours(adj, reply) & reply
                        and all(outgoing[v] & reply for v in bits(marks ^ reply))):
                    break
                reply = (reply - 1) & marks
            if not reply:
                break
        else:
            return True
    return False


def check_coloring():
    pairs = list(combinations(range(5), 2))
    petersen = graph(10, ((i, j) for i, j in combinations(range(10), 2)
                          if set(pairs[i]).isdisjoint(pairs[j])))
    examples = [("C" + str(n), cycle_graph(n)) for n in (4, 5, 6, 7, 9, 10, 11, 13)]
    examples.extend([("K4", graph(4, combinations(range(4), 2))), ("Petersen", petersen)])
    summary = {}
    for name, adj in examples:
        deg, order = degeneracy_order(adj, full(adj))
        check_greedy_cover(adj, deg, order)
        prior = 0
        for v in reversed(order):
            require(count(adj[v] & prior) <= deg, "reverse deletion bound")
            prior |= 1 << v
        ordinary = next(k for k in range(1, deg + 2) if colouring(adj, k) is not None)
        dp, method = dp_bounds(adj, ordinary, deg)
        paint = ordinary
        if len(adj) <= 5:
            require(paint_game(adj, paint) and not paint_game(adj, paint - 1), "exact paint game")
        elif paint < deg + 1:
            require(has_paint_orientation(adj, paint), "kernel strategy")
        require(max(ordinary, dp, paint) <= deg + 1, "greedy coloring bound")
        girth = min(map(len, cycles(adj, len(adj))))
        summary[name] = {"chi": ordinary, "degeneracy": deg, "DP": dp, "paint": paint,
                         "DP_certificate": method, "girth": girth}
        if name in ("C11", "C13"):
            # Three consecutive nonempty arcs form K3. Maximum degree at most
            # two survives vertex deletion, edge deletion, and edge contraction.
            arcs = [1, 2, full(adj) ^ 3]
            require(all(connected(adj, arc) for arc in arcs) and
                    quotient(adj, arcs) == graph(3, combinations(range(3), 2)), "cycle K3 model")
            require(max(map(count, adj)) == 2 and all(
                count(adj[u]) + count(adj[v]) - 2 - count(adj[u] & adj[v]) <= 2
                for u, v in edge_list(adj)), "cycle minor degree bound")
            summary[name]["Hadwiger_number"] = 3
    require((summary["C4"]["paint"], summary["C4"]["DP"]) == (2, 3), "twisted even cycle")
    require(summary["Petersen"]["DP"] == summary["Petersen"]["paint"] == 3, "Petersen bounds")
    require(summary["C11"]["chi"] == summary["C13"]["chi"] == 3, "sharp odd cycles")
    return summary
def check_numeric_estimates():
    def demand(test, label):
        require(test, label)

    # Bounds used in the table-free alternative to the K9 extremal theorem.
    for h, cap, denominator in ((5, 10, 6), (6, 10, 6), (7, 18, 6), (8, 36, 12),
                                (9, 72, 20), (10, 144, 22), (11, 192, 25), (12, 192, 30)):
        p = Q(1, denominator)
        demand(h - 2 > (cap - 2) * (p + (1 - p) ** (1 + h * h)), "alternative girth proof")
    for a, r, x in ((2, 24, Q(13, 50)), (3, 22, Q(9, 25))):
        demand(r * (1 - (2 ** (a - 1) - 1) * x ** (a - 1)) - comb(r, 2) * x ** (2*a-1) > 12,
               "alternative thirteen-branch model")
    demand(Q(16, 62) < Q(13, 50) and Q(18, 62) < Q(9, 25)
           and (Q(3482, 10000)*68-1)/63 < Q(9, 25), "triple probability bounds")
    demand(Q(23, 94) < Q(1, 4) and Q(7, 19) < Q(37, 100), "fourteen-branch estimates")
    for h in (9, 10):
        for c in (Q(19, 3), Q(31, 5), Q(6)):
            d = ceil_ratio(c.numerator * h, c.denominator) - 1
            demand(shore_value(d, 1, Q(1, 4), 2) >= Q(3, 2) * (d - 4) > 56,
                   "small girth coefficients")
    demand(Q(7477, 1000)*15 + Q(19, 8)*comb(15, 2) == Q(36153, 100) < 362,
           "quadratic density endpoint")
    # Close comparison in the girth-five column, with a coarser rational square root.
    ell, pl = Q(129, 2), Q(1161, 100)
    u = Q(455, 3407)
    demand(Q(3407, 1000)**2 < pl, "square-root direction")
    close = (Q(9*84, 50) + Q(41, 25)*(72*(1-u)-Q(50, 9))
             + 72*Q(41, 50)**2*(1-2*(1/ell+u))*(1-2/pl)/(Q(9, 50)*(1+176/pl**2)))
    demand(close > 176, "close girth-five row")
    demand(Q(1, 12) + Q(1, 150) == Q(9, 100) and 62 > Q(9, 100)*640,
           "girth-seven intermediate range")
    demand(Q(99, 100)**2*2*10001 > 40**2 and Q(99, 100)**2*2*32768 > 64**2,
           "girth-seven growing caps")
    demand(Q(9, 8)**2 < 2 and Q(9, 8)**3 < 2, "dyadic growth")
    demand(Q(35, 100)/(1-Q(1, 32768)) < Q(36, 100), "long packet factors")
    demand(16**2*30**2*64 < 28**2*32768, "tail assignment probability for six codegrees")
    demand(Q(283, 100) < Q(4*25, 15), "girth-specific tail")
    demand(Q(1, 4*32768//5) + Q(1, 200) < Q(51, 1000), "assignment failure bound")
    demand(32**2*640**3 < 2**80 and Q(3, 2*80) < Q(1, 8),
           "explicit cutoff and logarithmic derivative")
    for h in range(2, 9):
        demand(2**h <= 4*h*h <= 10*h*(2*h-3), "small-rank threshold")
    demand(sum(Q(3)**j/factorial(j) for j in range(5)) > 10
           and 60**2 < 36**2*3 and 50**2*9 > (3*40)**2, "rank endpoint at nine")
    demand(256-2 > 15*16 and 2**16 > 257, "rank endpoint at 256")
    demand(8*Q(9, 16)**4 < Q(7, 8) and Q(7, 8)**8 < Q(1, 2)
           and (1 << 796) > 40*20001+2, "bipartite example probability")
    return {"girth_five_H14_excess": str(close-176), "rank_small_H_values": 7,
            "girth_eleven_alternative_small_H_values": 8}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--output", default="verification_summary.json",
                        help="destination file, or - for standard output")
    options = parser.parse_args()
    bins_a, bins_b, single = check_certificates()
    mixed, refined = check_girth_bounds()
    result = {
        "appendix_A": {"intervals": 45, "density_bins": bins_a, "codegree_witnesses": single,
                       "mixed_witnesses": mixed, "range": [11, 32767]},
        "appendix_B": {"intervals": len(GENERAL_ENDS), "density_bins": bins_b, "range": [294, 10000]},
        "total_density_bins": bins_a + bins_b,
        "refined_caps": refined,
        "numeric_estimates": check_numeric_estimates(),
        "labelled_graphs": check_graph_domain(),
        "independent_blowup": check_blowup(),
        "exact_color_parameters": check_coloring(),
        "root_subsets_for_radius_partitions": check_radius_partitions(),
        "first_contraction": check_shore_expectation(),
        "odd_cycle_construction": check_odd_models(),
        "bipartite_alon_tarsi": check_bipartite_at(),
        "status": "passed",
    }
    data = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode("ascii")
    if options.output == "-":
        sys.stdout.buffer.write(data)
        return
    destination = Path(options.output)
    temporary = None
    try:
        with NamedTemporaryFile(dir=str(destination.parent), prefix="." + destination.name + ".",
                                suffix=".tmp", delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(data)
        os.replace(temporary, destination)
    finally:
        if temporary is not None:
            try:
                temporary.unlink()
            except FileNotFoundError:
                pass


if __name__ == "__main__":
    main()
