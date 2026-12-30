"""Check the finite claims about the two end parabolics of F4 in even characteristic.

Standard library only. The colors for the field of two elements are read from paper/exceptional.tex.
C is the intersection of the radicals of the two end parabolics and Z the product of the two
top root groups. Readings are linear forms on C/Z, which has a basis of eight roots.
"""
from collections import Counter
from math import comb, log2
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_roots import System, TEX

ROOTS = [tuple(map(int, r)) for r in "1111 1121 1122 1221 1222 1231 1242 1342".split()]
TOPS = {(2, 3, 4, 2), (1, 2, 3, 2)}


def weyl(s):
    """All Weyl transformations as images of the four simple roots."""
    start = tuple(s.simple)
    found, todo = {start}, [start]
    while todo:
        w = todo.pop()
        for a in s.simple:
            # the images of the simple roots under w, followed by the reflection in a
            y = tuple(s.reflect(a, x) for x in w)
            if y not in found:
                found.add(y)
                todo.append(y)
    return found


def act(w, x):
    return tuple(sum(c * image[k] for c, image in zip(x, w)) for k in range(4))


def inverse(w, s):
    table = {act(w, r): r for r in s.roots}
    return tuple(table[a] for a in s.simple)


def commutator(s, a, b):
    """Roots i*a + j*b, with i and j positive, that occur in characteristic two.
    Two short roots with a long sum have structure constant plus or minus two, so they commute."""
    out = []
    for i in (1, 2):
        for j in (1, 2):
            y = tuple(i * p + j * q for p, q in zip(a, b))
            if y in s.roots:
                if i == j == 1 and s.dot(a, a) == s.dot(b, b) == 2 and s.dot(y, y) == 4:
                    continue
                out.append(y)
    return out


def words(s):
    positive = lambda x: min(x) >= 0
    group = weyl(s)
    assert len(group) == 1152
    c = {r for r in s.roots if positive(r) and r[0] and r[3]}
    v1 = {r for r in s.roots if positive(r) and r[0]}
    v4 = {r for r in s.roots if positive(r) and r[3]}
    assert (len(v1), len(v4), len(v1 | v4), len(c)) == (15, 15, 20, 10)
    assert c - TOPS == set(ROOTS)
    # the commutator facts used for D/Z, in characteristic two
    for a in v1 | v4:
        for b in v1 | v4:
            for total in commutator(s, a, b):
                assert total in c
                if a in c or b in c or {a, b} <= v1 or {a, b} <= v4:
                    assert total in TOPS
                if {a, b} <= v1:
                    assert total == (2, 3, 4, 2)
                if {a, b} <= v4:
                    assert total == (1, 2, 3, 2)
    middle = s.simple[1:3]
    chosen = []
    for w in group:
        back = inverse(w, s)
        if all(positive(act(u, a)) for u in (w, back) for a in middle):
            chosen.append((w, back))
    counts = Counter()
    supports = []
    for w, back in chosen:
        kept = [i for i, r in enumerate(ROOTS) if act(back, r) not in c]
        counts[len(kept)] += 1
        supports.append((w, kept))
    assert counts == {0: 1, 3: 2, 4: 3, 5: 6, 6: 3, 7: 4, 8: 14}, counts
    singles = {tuple(s.reflect(a, x) for x in s.simple) for a in (s.simple[0], s.simple[3])}
    assert {w for w, kept in supports if len(kept) == 3} == singles
    assert [w for w, kept in supports if not kept] == [tuple(s.simple)]
    return supports


def root_matrix(s, a):
    """Action of the root element with parameter one on C/Z over the field of two elements.
    Column j holds the image of basis root j as a bit mask."""
    columns = []
    for b in ROOTS:
        down = 0
        while tuple(q - (down + 1) * p for p, q in zip(a, b)) in s.roots:
            down += 1
        mask, i = 0, 0
        while True:
            y = tuple(q + i * p for p, q in zip(a, b))
            if y not in s.roots:
                break
            if comb(down + i, i) % 2 and y not in TOPS:
                mask |= 1 << ROOTS.index(y)
            i += 1
        columns.append(mask)
    return tuple(columns)


def times(m, n):
    out = []
    for column in n:
        total = 0
        for j in range(8):
            if column >> j & 1:
                total ^= m[j]
        out.append(total)
    return tuple(out)


def pull(m):
    """The map form -> form composed with m, on all 256 bit masks."""
    table = [0] * 256
    for form in range(256):
        value = 0
        for j, column in enumerate(m):
            value |= (bin(column & form).count("1") & 1) << j
        table[form] = value
    return table


def dual_root(s, r):
    a, b, c, d = r
    return (d // 2, c // 2, b, a) if s.dot(r, r) == 4 else (d, c, 2 * b, 2 * a)


def two_elements(s, supports):
    block = re.search(r"\\begin\{verbatim\}\s*([0-6\s]+)\\end\{verbatim\}", TEX).group(1)
    color = [int(x) for x in "".join(block.split())]
    assert len(color) == 256
    middle = s.simple[1:3]
    generators = [root_matrix(s, tuple(sign * x for x in a)) for a in middle for sign in (1, -1)]
    one = tuple(1 << j for j in range(8))
    group, todo = {one}, [one]
    while todo:
        m = todo.pop()
        for g in generators:
            y = times(g, m)
            if y not in group:
                group.add(y)
                todo.append(y)
    assert len(group) == 720                              # Sp4(2)
    graph = tuple(1 << ROOTS.index(dual_root(s, r)) for r in ROOTS)
    assert times(graph, graph) == one
    assert all(times(times(graph, g), graph) in group for g in generators)
    maps = [pull(g) for m in group for g in (m, times(m, graph))]
    assert len({tuple(table) for table in maps}) == 1440
    everything = set(range(7))

    # identity: a form and its transport share each color
    for table in maps:
        assert {color[x] for x in range(1, 256) if color[x] == color[table[x]]} == everything

    # words of length at least two: the ends are independent
    longer = [kept for _, kept in supports if len(kept) > 3]
    assert len(longer) == 30
    for kept in longer:
        forms = [x for x in range(1, 256) if all(i in kept for i in range(8) if x >> i & 1)]
        for table in maps:
            assert {color[table[x]] for x in forms} == everything

    # the letter 1: three free coordinates, four shared, the last one zero
    letter = [s.reflect(s.simple[0], r) for r in ROOTS]
    assert all(y not in ROOTS and y not in TOPS for y in letter[:3])
    assert letter[3:7] == ROOTS[3:7] and letter[7] == (2, 3, 4, 2)
    sizes = []
    for c in range(7):
        sets = {sum({1 << (x >> 3) for x in range(1, 128) if color[table[x]] == c}) for table in maps}
        sizes.append(len(sets))
        assert all(a & b for a in sets for b in sets)
    assert sizes == [168, 171, 174, 168, 159, 148, 159], sizes
    print("PASS q = 2: 1440 maps; identity, thirty longer words, single letters", sizes)


def bound(q):
    f = log2(q)
    h = (q - 1) ** 2 * q ** 4 * (q ** 2 - 1) * (q ** 4 - 1)
    return 56 * (2 * (q + 1) * (q ** 2 + 1) * (6 / 7) ** (q ** 3 - 1)
                 + 30 * (q + 1) ** 2 * (q ** 2 + 1) * (6 / 7) ** (q ** 4 - 1)
                 + 2 * f * h * (48 / 49) ** (q ** 8 - 1))


if __name__ == "__main__":
    system = System("F4")
    kept = words(system)
    print("PASS 1152 Weyl transformations, 33 words, frequency table 0:1 3:2 4:3 5:6 6:3 7:4 8:14")
    assert bound(4) < 0.58 and bound(8) < bound(4)
    print(f"PASS failure bound at q = 4: {bound(4):.4f}")
    two_elements(system, kept)
