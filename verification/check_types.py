"""Partition the torus types of PSL(2,q) into compatible triples, for the finite ranges of q.

Standard library only. Written from the statements in the paper, not from the search programs.
For each q the program finds the triples by augmenting paths and then checks them again
from the definition: they are disjoint, they cover the required types, and every triple
passes the discriminant test and the conditions on exchanging types.

Notation. D is the field without 0 and -1. For types x, y, z put
    disc = (z-x-y-2xy)^2 - 4xy(1+x)(1+y).
The triple is compatible when disc is zero or a square (split torus) or zero or a
nonsquare (nonsplit torus). A type x is exchanging when 1+x is a nonzero square.
"""
import sys


class Field:
    """F_p or F_{p^3}. Elements are integers 0..q-1, read in base p as polynomial coefficients."""

    def __init__(self, p, e):
        assert e in (1, 3)
        self.p, self.e, self.q = p, e, p ** e
        if e == 3:
            # a monic cubic without roots is irreducible: x^3 = c1*x + c0
            self.c = next((c0, c1) for c1 in range(p) for c0 in range(1, p)
                          if all((x ** 3 - c1 * x - c0) % p for x in range(p)))
        self.squares = {self.mul(a, a) for a in range(1, self.q)}
        assert len(self.squares) == (self.q - 1) // 2

    def vec(self, a):
        return a % self.p, a // self.p % self.p, a // self.p ** 2

    def num(self, v):
        return sum((x % self.p) * self.p ** i for i, x in enumerate(v))

    def add(self, *args):
        if self.e == 1:
            return sum(args) % self.p
        return self.num([sum(c) for c in zip(*map(self.vec, args))])

    def neg(self, a):
        return -a % self.p if self.e == 1 else self.num([-x for x in self.vec(a)])

    def mul(self, a, b):
        if self.e == 1:
            return a * b % self.p
        u, w, r = self.vec(a), self.vec(b), [0] * 5
        for i in range(3):
            for j in range(3):
                r[i + j] += u[i] * w[j]
        c0, c1 = self.c
        for k in (4, 3):
            r[k - 2] += c1 * r[k]
            r[k - 3] += c0 * r[k]
        return self.num(r[:3])

    def chi(self, a):
        return 0 if a == 0 else 1 if a in self.squares else -1


def disc(F, x, y, z):
    xy = F.mul(x, y)
    s = F.add(z, F.neg(x), F.neg(y), F.neg(xy), F.neg(xy))
    t = F.mul(xy, F.mul(F.add(1, x), F.add(1, y)))
    return F.add(F.mul(s, s), *[F.neg(t)] * 4)


def match(rows, columns, ok):
    owner = {}

    def augment(r, seen):
        for c in columns:
            if c not in seen and ok(r, c):
                seen.add(c)
                if c not in owner or augment(owner[c], seen):
                    owner[c] = r
                    return True
        return False

    if len(rows) != len(columns) or not all(augment(r, set()) for r in rows):
        return None
    return [(*r, c) for c, r in owner.items()]


def pairs_and_centre(F):
    centre = next(x for x in range(1, F.q) if F.add(x, x, 1) == 0)
    partner = lambda x: F.add(F.neg(x), F.neg(1))
    D = [x for x in range(1, F.q) if F.add(x, 1) != 0]
    pairs = [(x, partner(x)) for x in D if x < partner(x)]
    assert 2 * len(pairs) + 1 == F.q - 2
    return D, pairs, centre


def eleven(F):
    """q = 11 mod 12, nonsplit: D splits into compatible triples of distinct types."""
    D, pairs, centre = pairs_and_centre(F)
    m = (F.q - 2) // 3
    ok = lambda r, z: F.chi(disc(F, *r, z)) <= 0
    # as in the paper, the kept pairs are those of x = 1, ..., m
    assert [r[0] for r in pairs[:m]] == list(range(1, m + 1))
    found = match(pairs[:m], [z for r in pairs[m:] for z in r] + [centre], ok)
    assert found, F.q
    assert sorted(x for t in found for x in t) == D
    assert all(F.chi(disc(F, *t)) <= 0 for t in found)
    return len(found)


def odd_torus(F, split):
    """q = 7 mod 12 (split) or 5 mod 12 (nonsplit): the matched triples of distinct types."""
    D, pairs, centre = pairs_and_centre(F)
    ex = lambda x: F.chi(F.add(1, x)) == 1
    good = (lambda d: d >= 0) if split else (lambda d: d <= 0)
    ok = lambda r, z: z == "L" or good(F.chi(disc(F, *r, z)))
    k = F.q // 12
    kind = lambda r: ex(r[0]) + ex(r[1])
    options = [None]
    if split:
        options = [r for r in pairs if kind(r) + ex(centre) == 2 and ok(r, centre)]
    for reserved in options:
        rest = [r for r in pairs if r != reserved]
        mixed = [r for r in rest if kind(r) == 1]
        double = [r for r in rest if kind(r) == 2]
        neither = [r for r in rest if kind(r) == 0]
        a = len(mixed) // 2
        b = 2 * k - a
        if not 0 <= b <= len(double):
            continue
        for shift in range(20):
            M, W = mixed[shift:] + mixed[:shift], double[shift:] + double[:shift]
            single = [z for r in M[:a] + W[:b] for z in r]
            single.append("L" if split else centre)
            stable = [z for z in single if z != "L" and not ex(z)]
            moving = [z for z in single if z == "L" or ex(z)]
            one = match(M[a:], stable, ok)
            two = match(W[b:] + neither, moving, ok)
            if one is not None and two is not None:
                triples = one + two
                used = [x for t in triples for x in t] + ([*reserved, centre] if split else [])
                assert sorted(map(str, used)) == sorted(map(str, D + (["L"] if split else [])))
                for t in triples:
                    assert t[2] == "L" or good(F.chi(disc(F, *t)))
                    assert sum(x == "L" or ex(x) for x in t) % 2 == 1
                if split:
                    assert good(F.chi(disc(F, *reserved, centre)))
                    assert sum(map(ex, (*reserved, centre))) == 2
                return len(triples) + bool(split)
    raise AssertionError(f"no partition found at q={F.q}")


def extension(F):
    """q = 5 or 11 mod 12, nonsplit: compatible triples x, -1-x, z covering D, where the
    first two types have the same value of chi(x(1+x)) and the third has the opposite value."""
    D, pairs, centre = pairs_and_centre(F)
    k = F.q // 12
    sign = lambda x: F.chi(F.mul(x, F.add(1, x)))
    ok = lambda r, z: F.chi(disc(F, *r, z)) <= 0
    plus = [r for r in pairs if sign(r[0]) == 1]
    minus = [r for r in pairs if sign(r[0]) == -1]
    a = k + (F.q % 12 == 11)
    for shift in range(20):
        P, M = plus[shift:] + plus[:shift], minus[shift:] + minus[:shift]
        single = [z for r in P[:a] + M[:k] for z in r] + [centre]
        one = match(P[a:], [z for z in single if sign(z) == -1], ok)
        two = match(M[k:], [z for z in single if sign(z) == 1], ok)
        if one is not None and two is not None:
            triples = one + two
            assert sorted(x for t in triples for x in t) == D
            for x, y, z in triples:
                assert ok((x, y), z) and sign(x) == sign(y) == -sign(z) != 0
            return len(triples)
    raise AssertionError(f"no partition found at q={F.q}")


def primes(bound):
    return [p for p in range(2, bound) if all(p % d for d in range(2, int(p ** .5) + 1))]


if __name__ == "__main__":
    sys.setrecursionlimit(20000)
    P = primes(1800)
    done = [(q, eleven(Field(q, 1))) for q in P if q < 600 and q % 12 == 11]
    print(f"PASS q = 11 mod 12, q < 600: {len(done)} fields, largest {done[-1][0]}")
    for r, split, cube in ((7, True, 7), (5, False, 5)):
        done = [(q, odd_torus(Field(q, 1), split)) for q in P if q % 12 == r and q > 7]
        done.append((cube ** 3, odd_torus(Field(cube, 3), split)))
        print(f"PASS q = {r} mod 12, 7 < q < 1800: {len(done)} fields, with {cube}^3 included")
    for r, cube in ((5, 5), (11, None)):
        done = [(q, extension(Field(q, 1))) for q in P if q % 12 == r and 5 < q < 1250]
        if cube:
            done.append((cube ** 3, extension(Field(cube, 3))))
        print(f"PASS signed partition, q = {r} mod 12, 5 < q < 1250: {len(done)} fields")
