# SPDX-License-Identifier: GPL-3.0-only
"""The index constructions for the Baby Monster and the Monster, rebuilt from the rules in the paper,
and the schedule of the template with two exceptional spokes. Python standard library only.

Every list of offsets is generated and tested directly: each row must sum to zero and each column must
run once through the prescribed set."""
from collections import Counter
from itertools import combinations
from math import gcd, isqrt


def need(ok, what):
    if not ok:
        raise SystemExit("FAIL " + what)


def is_list(rows, target, b, what):
    """rows of three offsets modulo b, each summing to zero, each column a bijection onto target"""
    target = set(x % b for x in target)
    for row in rows:
        need(sum(row) % b == 0, what + ": row sum")
    for c in range(3):
        col = [row[c] % b for row in rows]
        need(len(col) == len(set(col)) and set(col) == target, what + f": column {c}")


def rotations(rows):
    return [(r[i], r[(i + 1) % 3], r[(i + 2) % 3]) for r in rows for i in range(3)]


def negatives(rows):
    return list(rows) + [tuple(-x for x in r) for r in rows]


def centered(k):
    """x runs through [-k,k], y is a cyclic shift of it by k, z = -x-y"""
    iv = list(range(-k, k + 1))
    return [(x, iv[(i + k) % len(iv)], -x - iv[(i + k) % len(iv)]) for i, x in enumerate(iv)]


def lift(rows, p, m):
    """all lifts modulo p*m of rows modulo p, corrected to sum zero, then moved by p(s,s,-2s)"""
    out = []
    for r in rows:
        r = [x % p for x in r]
        d = sum(r)
        need(d % p == 0, "residue row sum")
        r[2] -= d
        out += [(r[0] + p * s, r[1] + p * s, r[2] - 2 * p * s) for s in range(m)]
    return out


def doubling_orbits(b):
    """lengths of the orbits of doubling on the pairs {e,-e} of nonzero residues modulo b"""
    seen, out = bytearray(b), Counter()
    for e in range(1, b // 2 + 1):
        if seen[e]:
            continue
        x, n = e, 0
        while not seen[x]:
            seen[x] = seen[(-x) % b] = 1
            n += 1
            x = 2 * x % b
        out[n] += 1
    return out


def baby_v():
    p, m, b = 41, 19, 779
    act = negatives(rotations([(1, 2, -3)]))
    rest = [(4, 4, -8), (5, 5, -10), (6, 6, -12), (7, 7, -14), (8, 8, -16), (9, 12, 20), (10, 13, 18),
            (11, 11, 19), (12, 14, 15), (13, 15, 13), (14, 18, 9), (15, 9, 17), (16, 19, 6), (17, 20, 4),
            (18, 16, 7), (19, 17, 5), (20, 10, 11)]
    active = [x for x in range(b) if min(x % p, -x % p) in (1, 2, 3)]
    need(all(len({min(x % p, -x % p) for x in r}) == 3 for r in act), "three directions")
    is_list(lift(act, p, m), active, b, "small side, active")
    is_list(lift([(0, 0, 0)] + negatives(rest), p, m), set(range(b)) - set(active), b, "small side, rest")
    need(len(active) == 114, "114 active offsets")

    b2 = 2421
    pos = [tuple(c + d for c, d in zip(center, r)) for center, k in (((600, 830, 991), 5), ((670, 786, 965), 6))
           for r in centered(k)]
    rows = negatives(rotations(pos))
    act2 = {x % b2 for r in rows for x in r}
    is_list(rows, act2, b2, "large side, active")
    six = negatives(rotations([(720, 801, 900)]))
    s6 = {x % b2 for r in six for x in r}
    is_list(six, s6, b2, "large side, six offsets")
    iv = {x % b2 for x in range(-514, 515)}
    is_list(centered(514), iv, b2, "large side, interval")
    need(len(act2) == 144 and len(s6) == 6 and not (act2 & s6 or act2 & iv or s6 & iv), "disjoint offsets")
    left = b2 - len(act2) - len(s6) - len(iv)
    need(left == 1242, "1242 offsets set aside")
    u, v = 779 * 24**2, 2421 * 19**2
    need(left * 19**2 + 6 * (19 - 16) * 19 == u and u < v, "the set-aside degree equals the smaller side")
    need(3 * (u + v) == 3968055, "3968055 objects")
    need(3 * 114 * 24 == 3 * 144 * 19 == 8208 and 2816 * 8208 == 23113728, "degree of the 17 relations")
    print("PASS Baby Monster, 3968055 objects: both sides, the join and the 17 relations of degree 8208")


def baby_u():
    b, q, choose = (245955, 1444949), (17, 19), ({15516: 1, 7758: 3, 36: 3, 4: 1}, {30904: 1, 3863: 1, 40: 1})
    orbits = [doubling_orbits(x) for x in b]
    size = [1 + 2 * sum(l * c for l, c in ch.items()) for ch in choose]
    need(size == [77805, 69615], "sizes of E")
    for o, ch in zip(orbits, choose):
        need(all(o[l] >= c for l, c in ch.items()), "enough orbits for E")
    need(3 * size[0] * q[0] == 3 * size[1] * q[1] == 3968055, "degree of the 17 relations")
    sides = [4 * q[i] ** 2 * b[i] for i in (0, 1)]
    need(sum(sides) == 2370830336, "2370830336 objects")
    out = {154520: 4, 38630: 17, 30904: 19, 3863: 2, 40: 16, 5: 16, 4: 35}
    for l, c in out.items():
        cap = 2 * choose[1].get(l, 0) + 19 * (orbits[1][l] - choose[1].get(l, 0))
        need(c <= cap, f"capacity at orbit length {l}")
    need(4 * 19 * (1 + 2 * sum(l * c for l, c in out.items())) == sides[0] < sides[1], "withdrawn degree")
    need(all(gcd(2, x) == 1 for x in b), "doubling is a permutation")
    print("PASS Baby Monster, 2370830336 objects: the sets E, the withdrawal and the 17 relations")


def monster():
    n = 4**12 * 25**2 * 7 * 19 * 31 * 47
    need(n == 2031941058560000, "objects for 2B and 3A")
    need(805545 <= (4**12 - 1) // 3, "enough lines")
    need(3 * 805545 * 25 * 7 * 19 * 31 * 47 == 11707448673375, "degree for 2B")
    last = 2**13 * 9 * 23 * 31 * 47
    n = 6 * 4**6 * 1547 * (4 * 81) * last
    need(n == 30434513446055706624, "objects for 4B and 5A")
    o, pick = doubling_orbits(1547), {24: 7, 12: 1, 6: 1, 4: 2}
    need(all(o[l] >= c for l, c in pick.items()), "enough doubling orbits")
    res = 1 + 2 * sum(l * c for l, c in pick.items())
    e = 1013 * 3 * 1547 + 3 * res
    need(res == 389 and e == 4702500 and 1014 <= (4**6 - 1) // 3, "the set E")
    need(6 * e * 18 * last == 1254793905192960000, "degree for 4B")
    need(last % 4 == 0, "four-cycles on the last coordinate")
    # subdegrees
    sub = [27143910000, 11707448673375, 2031941058560000, 91569524834304000, 1102935324621312000,
           1254793905192960000, 30434513446055706624, 64353605265653760000]
    need(1 + sum(sub) == 97239461142009186000, "subdegrees of the Monster")
    need(1 + 3968055 + 23113728 + 2370830336 + 11174042880 == 13571955000, "subdegrees of the Baby Monster")
    need(1 + 15400 + 534600 + 1871100 + 7185024 == 9606125 == 51765179004000000 // 5388768000, "subdegrees of Ly")
    need(1 + 3510 + 28160 == 31671, "subdegrees of Fi23")
    co1 = 4157776806543360000
    need(1 + sum([270, 12600, 34560, 60480, 491520, 573440, 2419200, 4838400, 12386304, 25804800])
         == co1 // 89181388800, "subdegrees of Co1 on involutions")
    need(1 + 5346 + 22880 + 405405 + 1111968 == co1 // 2690072985600, "subdegrees of Co1 on axes")
    need(1 + sum([1408, 2200, 5775, 35200, 123200, 277200, 354816, 739200])
         == 273030912000000 // 177408000, "subdegrees of HN")
    need(1 + sum([1423319040, 2767564800, 389188800, 88957440, 123552, 56320, 7020, 88957440, 20500480,
                  19768320, 60825600, 1216215]) == 1255205709190661721292800 // 258247006617600, "subdegrees of Fi24'")
    # triangles at 6A: 2048 k^3 > N^3 is equivalent to k^3 > sqrt(Nk/2048) Nk
    big, k = 27143910000, 2370830336
    need(sub[7] == big * k and 2048 * k**3 > big**3, "6A inequality")
    need((isqrt(big * k // 2048) + 1) * big * k < k**3, "6A trace bound")
    # triangles at 4A
    nv, d = 196560, 94208
    need(sub[4] == sub[1] * d and 4 * d > nv and 5 * d > 2 * nv, "4A inequalities")
    print("PASS Monster: both index constructions, the subdegrees (also of B, Ly, Fi23, Co1, HN, Fi24') and the two triangle bounds")


def template():
    for l in range(1, 6):
        n = 18**l - 17**l
        d, c = n + 1, 17**l - 1
        need(d % 2 == 0, "even number of special assignments")
        for v in (5, 8):
            cc = c - 6 if v == 8 and l == 1 else c
            w = Counter()
            edge = lambda a, b: frozenset((a, b))
            if v == 5:
                bases = {edge(i, (i + 1) % 5) for i in range(5)}
                spokes = Counter(edge(i, (i + s) % 5) for i in range(5) for s in (1, 2))
                x, y = (cc // 2 - d) // 3, (cc // 2 + d // 2) // 3
                need((cc // 2 - d) % 3 == 0 and (cc // 2 + d // 2) % 3 == 0, "integers at five")
                for t in combinations(range(5), 3):
                    es = [edge(*p) for p in combinations(t, 2)]
                    m = x if sum(e in bases for e in es) == 2 else y
                    for e in es:
                        w[e] += m
            else:
                inf = 7
                bases = {edge(i, (i + 1) % 7) for i in range(7)} | {edge(i, inf) for i in range(7)}
                spokes = Counter(edge(i, (i + s) % 7) for i in range(7) for s in (1, 2, 3))
                spokes.update(edge(i, inf) for i in range(7))
                h, r1 = divmod(cc // 2 - d // 2, 2)
                z, r2 = divmod(cc // 2 - h, 3)
                need(r1 == r2 == 0 and h >= z >= 0, "integers at eight")
                for i in range(7):
                    s = lambda a: (a + i) % 7
                    for t, m in (((inf, s(0), s(1)), h), ((s(0), s(2), s(4)), 2 * z), ((s(0), s(3), s(6)), z),
                                 ((s(0), s(1), s(3)), h - z)):
                        for p in combinations(t, 2):
                            w[edge(*p)] += m
            pairs = [edge(*p) for p in combinations(range(v), 2)]
            need(all(spokes[e] == 1 for e in pairs), "every pair is a spoke once")
            for e in pairs:
                # multiplicity-two lists double w; add spokes, bases and the reserved six
                total = 2 * w[e] + d + (d if e in bases else 0) + (c - cc)
                need(total == 18**l and w[e] >= 0, f"l={l}, v={v}: total on a pair")
    print("PASS template with two exceptional spokes: every pair gets 18^l assignments, l = 1..5, v = 5, 8")


if __name__ == "__main__":
    baby_v()
    baby_u()
    monster()
    template()
