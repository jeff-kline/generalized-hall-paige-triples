"""Verify the four middle alternating certificates, using only the standard library.

Run with no arguments to check all four, or give the degrees to check.
With --negative, duplicate the first right projection in its own list.
The modified list must be rejected by the mathematical check.
"""
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path
from time import monotonic
import sys
import zlib


class BadWitness(ValueError):
    pass


def require(ok, why):
    if not ok:
        raise BadWitness(why)


class Stream:
    """Unsigned fields from low to high bits within each byte."""
    def __init__(self, data):
        self.data, self.pos = data, 0

    def get(self, limit):
        width = (limit - 1).bit_length()
        start = self.pos // 8
        shift = self.pos % 8
        self.pos += width
        end = (self.pos + 7) // 8
        require(end <= len(self.data), 'truncated certificate')
        field = int.from_bytes(self.data[start:end], 'little') >> shift
        value = field & ((1 << width) - 1)
        require(value < limit, 'field out of range')
        return value

    def finish(self):
        require((self.pos+7)//8 == len(self.data), 'trailing bytes')
        if self.pos % 8:
            require(self.data[-1] >> (self.pos % 8) == 0, 'nonzero padding')


def even_permutation(n, rank):
    # Consecutive permutations of lexicographic ranks 2r,2r+1 differ
    # by one swap of the final pair. Decode their common prefix.
    available = list(range(n))
    images = []
    parity = 0
    for length in range(n-1, 1, -1):
        digit, rank = divmod(rank, factorial(length)//2)
        images.append(available.pop(digit))
        parity ^= digit & 1
    return bytes(images + available[::1-2*parity])


def normalizer(n):
    """Rotate source blocks by target block names, then fix target origins."""
    k = n//3
    rotate = {}
    for a,b,c in permutations(range(n),3):
        if a//3 == b//3 == c//3:
            continue
        t = bytes((a,b,c))
        rotate[t] = min((t,t[1:]+t[:1],t[2:]+t[:2]),
                        key=lambda u: tuple(i//3 for i in u))
    starts = range(0,3*k,3)
    tables = [bytes(3*(j//3)+(j-i)%3 for j in range(n)) for i in range(3)]

    def key(g):
        try:
            ordered = b''.join(rotate[g[j:j+3]] for j in starts) + g[3*k:]
        except KeyError:
            raise BadWitness('image of a whole marked triple') from None
        first = [None]*k
        out = bytearray()
        for a in ordered:
            b = a//3
            if b < k:
                if first[b] is None:
                    first[b] = tables[a%3]
                a = first[b][a]
            out.append(a)
        return bytes(out)
    return key


def verify(n, negative=False):
    require(n in range(10,14), 'unsupported degree')
    k = n//3
    size = sum((-6)**i * comb(k,i)**2 * factorial(i) * factorial(n-3*i)
               for i in range(k+1)) // 2
    cells, remainder = divmod(size, 9**k)
    require(remainder == 0 and cells % 2 == 0, 'bad count')
    m = cells//2
    path = Path(__file__).with_name('middle-%d.bin' % n)
    archive = zlib.decompressobj()
    stream = Stream(archive.decompress(path.read_bytes()))
    require(archive.eof and not archive.unused_data, 'bad compressed stream')
    key = normalizer(n)
    X = [even_permutation(n, stream.get(factorial(n)//2)) for _ in range(cells)]
    index = {key(g): i for i,g in enumerate(X)}
    require(len(index) == cells, 'repeated cell')
    half = bytes(stream.get(2) for i in range(cells))
    parts = [[i for i,b in enumerate(half) if b == t] for t in (0,1)]
    require(len(parts[0]) == m, 'unequal halves')
    z = bytes((1,0,2,4,3,5)) + bytes(range(6,n))
    identity = bytes(range(n))
    z_table = bytes.maketrans(identity,z)
    for i,g in enumerate(X):
        inv = bytearray(n)
        for a,b in enumerate(g):
            inv[b] = a
        for p in (g.translate(z_table),bytes(g[j] for j in z)):
            j = index[key(p)]
            require(i != j and half[i] == half[j], 'bad endpoint shift')
        require(half[i] == half[index[key(bytes(inv))]], 'inverse changes half')
    V = []
    for shifts in product(range(3),repeat=k):
        V.append(bytes(3*(a//3)+(a+shifts[a//3])%3 for a in range(3*k))
                 + identity[3*k:])
    for mask in range(8):
        left = parts[mask & 1]
        right = parts[(mask >> 1) & 1]
        desired = mask >> 2
        seen_y = bytearray(m)
        seen_product = bytearray(cells)
        for row,x in enumerate(left):
            h,j = divmod(stream.get(m*len(V)), m)
            if row == 0:
                initial = j
            elif negative and mask == 0 and row == 1:
                j = initial
            require(not seen_y[j], 'duplicate right cell')
            seen_y[j] = 1
            # The product is X[x] V[h] X[right[j]], composed right to left.
            a,b = X[x],V[h]
            g = bytes(a[b[c]] for c in X[right[j]])
            r = index[key(g)]
            require(half[r] == desired and not seen_product[r], 'bad product projection')
            seen_product[r] = 1
        require(sum(seen_y) == sum(seen_product) == m, 'incomplete list')
    stream.finish()
    print('Verified degree',n,'cells',cells,'labels',size)


if __name__ == '__main__':
    args = sys.argv[1:]
    negative = '--negative' in args
    degrees = [int(s) for s in args if s != '--negative']
    for n in degrees or range(10,14):
        start = monotonic()
        try:
            verify(n, negative)
        except BadWitness as exc:
            if not negative or str(exc) != 'duplicate right cell':
                raise
            print('Rejected altered degree',n,'certificate:',exc)
        else:
            if negative:
                raise RuntimeError('altered certificate accepted')
        print('Elapsed %.2f s' % (monotonic()-start), flush=True)

