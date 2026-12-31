# SPDX-License-Identifier: GPL-3.0-only
"""Orbit sizes printed in the paper for Fi24', J4 and Th: with the inside they add up to the index of the
stabilizer. Also the multiplicities printed for the template with two exceptional spokes, l = 1..5.
Uses only the standard library."""


def need(ok, what):
    if not ok:
        raise SystemExit("FAIL " + what)
    print("PASS " + what)


def powers(text):
    """'1^3 2^11 3' -> [(1,3),(2,11),(3,1)]"""
    return [tuple(int(x) for x in (t + "^1").split("^")[:2]) for t in text.split()]


fi24 = 1255205709190661721292800
lines = [327600, 85293, 318427200, 1910563200, 6448150800, 3396556800, 1432922400, 41932800, 72800, 89557650,
         122821920, 318427200, 393120, 1166400]
need(fi24 % 89139236659200 == 0 and 1 + sum(lines) == fi24 // 89139236659200, "Fi24' on lines: 14 outside orbits")

j4 = 86775571046077562880
orb = [1386, 110880, 18480, 63360, 8110080, 887040, 3548160, 3548160, 21288960, 42577920, 7096320, 7096320,
       113541120, 340623360, 56770560, 340623360, 681246720, 990904320, 1362493440]
need(len(orb) == 19 and j4 % 21799895040 == 0 and 1 + sum(orb) == j4 // 21799895040, "J4 on 2A: 19 outside orbits")
need(all(21799895040 % r == 0 for r in orb), "J4: every orbit size divides the order of the stabilizer")
for i, r in enumerate(orb):
    q, s = (2 if i < 4 else 1), 21799895040 // r
    need(r * q % 4 == 0 and s % (2 * q * q) == 0, f"J4 orbit {i + 2}: both factors even at four and six")
    if i + 2 != 4:
        need(r * q % 12 == 0, f"J4 orbit {i + 2}: r q / 6 even")

th = 90745943887872000
two = powers("1^3 2^11 3 4 6^6 9 18 20 24^4 32 162 192 216 1512 2688 3072 344064")
three = powers("1^107 2^31 3^25 4^14 6^22 8^4 9^5 12^3 16 18^2 24^4 27 42 48 54^2 72 84 96^2 108 162 168 324 576 "
               "1944 2688 4374 17496")
for name, h, rows, count, index in (("involutions", 92897280, two, 37, 976841775),
                                    ("axes of order three", 25474176, three, 236, 3562272000)):
    need(th == h * index and sum(c for _, c in rows) == count, f"Th on {name}: {count} outside orbits")
    need(all(h % s == 0 for s, _ in rows) and 1 + sum(c * (h // s) for s, c in rows) == index,
         f"Th on {name}: the orbits add up to {index}")

printed = [(2, 3, 2, 1), (36, 54, 63, 27), (512, 972, 998, 486), (6768, 17496, 15516, 8748),
           (80072, 314928, 237536, 157464)]
for l, row in enumerate(printed, 1):
    d, c0 = 18**l - 17**l + 1, 17**l - 1
    c, t = c0 // 2, d // 2
    c8 = (c0 - (6 if l == 1 else 0)) // 2
    h = (c8 - t) // 2
    ok = c0 % 2 == d % 2 == (c - 2 * t) % 3 == (c + t) % 3 == (c8 - t) % 2 == (c8 - h) % 3 == 0
    need(ok and ((c - 2 * t) // 3, (c + t) // 3, h, (c8 - h) // 3) == row, f"template multiplicities, l = {l}")
