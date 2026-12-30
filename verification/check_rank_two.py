"""Check the finite claims about the hexagon, the octagon and the bipartitions of four symbols.

Standard library only. Hexagon roots are pairs (i, j) for i*a + j*b with a short and b long.
Octagon roots are 1 to 8, with None for a negative image.
"""
from itertools import combinations, product


def hexagon():
    reflect = {"a": lambda x: (3 * x[1] - x[0], x[1]), "b": lambda x: (x[0], x[0] - x[1])}
    simple = {"a": (1, 0), "b": (0, 1)}
    roots, todo = set(simple.values()), list(simple.values())
    while todo:
        x = todo.pop()
        for f in reflect.values():
            if f(x) not in roots:
                roots.add(f(x))
                todo.append(f(x))
    assert len(roots) == 12
    positive = {x for x in roots if min(x) >= 0}

    def act(word, x):
        for letter in reversed(word):
            x = reflect[letter](x)
        return x

    everything = {}
    for n in range(7):
        for start in "ab":
            word = "".join("ab"[("ab".index(start) + i) % 2] for i in range(n))
            everything.setdefault((act(word, (1, 0)), act(word, (0, 1))), word)
    assert len(everything) == 12
    table = {("b", "a"): [(0, 1), (1, 1), (3, 2)], ("a", "b"): [(1, 0), (3, 1), (2, 1)]}
    for (r, h), listed in table.items():
        spot = "ab".index(r)
        radical = {x for x in positive if x[spot]}
        for word, root in zip([r, r + h + r, r + h + r + h + r], listed):
            half = word[:len(word) // 2]
            assert act(half, simple[word[len(word) // 2]]) == root and root in radical
            assert act(word, root) == tuple(-c for c in root)
            image = act(word, simple[h])
            assert image == simple[h] if len(word) == 5 else image in radical
            kept = {x for x in radical if act(word, x) in radical}
            assert simple[r] not in kept
            if len(word) == 5:
                assert not kept
            elif r == "b":
                assert (1, 1) not in kept                 # the field of three elements
        level_one = {x for x in radical if x[spot] == 1}
        if r == "b":
            assert level_one == {(0, 1), (1, 1), (2, 1), (3, 1)}
        # every word other than the two ends lies in exactly one oriented cell
        middle = [e + s + f for s in (r, r + h + r) for e in ("", h) for f in ("", h)]
        middle += [h, r + h + r + h + r]
        images = {(act(w, (1, 0)), act(w, (0, 1))) for w in middle}
        ends = {(act(w, (1, 0)), act(w, (0, 1))) for w in ("", "ababab")}
        assert len(images) == len(middle) == 10 and images | ends == set(everything)
    # the root opposite the retained one is strongly orthogonal to it
    for x, y in (((3, 2), (1, 0)), ((2, 1), (0, 1))):
        assert all((i * x[0] + j * y[0], i * x[1] + j * y[1]) not in roots
                   for i in range(-3, 4) for j in range(-3, 4) if i and j)
    print("PASS hexagon: words, reflecting roots, radicals and the ten oriented words")


def octagon():
    step = {"r": lambda i: 10 - i if i > 1 else None, "h": lambda i: 8 - i if i < 8 else None}

    def act(word, i):
        for letter in reversed(word):
            i = step[letter](i)
            if i is None:
                return None
        return i

    kept = {}
    for word in ("r", "rhr", "rhrhr", "rhrhrhr"):
        kept[len(word)] = [i for i in range(1, 8) if act(word, i) in range(1, 8)]
        assert (act(word, 8) == 8) == (len(word) == 7)
    assert kept == {1: [3, 4, 5, 6, 7], 3: [5, 6, 7], 5: [7], 7: []}
    sizes = [2 if i % 2 else 1 for i in range(1, 9)]
    assert sum(sizes) == 12 and sum(sizes[:7]) == 11
    print("PASS octagon: intersections", kept)


def bipartitions():
    halves = [frozenset(c) for c in combinations(range(4), 2) if 0 in c]
    assert len(halves) == 3
    for x, y in combinations(halves, 2):
        assert len({(i in x, i in y) for i in range(4)}) == 4
    # one free bit per edge gives each endpoint pair of a prescribed half exactly once
    for x0, x1, x2 in product(halves, repeat=3):
        for y0, y1, y2 in product(halves, repeat=3):
            if x0 == y0 or x1 == y1 or x2 == y2:
                continue
            # edges 01, 12, 02 read (x0, x1), (y1, x2), (y0, y2)
            for sums in product((0, 1), repeat=3):
                seen = [set(), set(), set()]
                for e in product((0, 1), repeat=3):
                    want = [((x0, e[0]), (y0, e[2])), ((x1, e[0] ^ sums[0]), (y1, e[1])),
                            ((x2, e[1] ^ sums[1]), (y2, e[2] ^ sums[2]))]
                    v = [next(i for i in range(4) if all((i in s) == bool(b) for s, b in w)) for w in want]
                    for bag, pair in zip(seen, ((v[0], v[1]), (v[1], v[2]), (v[0], v[2]))):
                        bag.add(pair)
                assert [len(bag) for bag in seen] == [8, 8, 8]
    print("PASS bipartitions: any two are independent and every half is used once")


if __name__ == "__main__":
    hexagon()
    octagon()
    bipartitions()
