"""Check the subdivided clique in prime fields of order 1 modulo 4 up to 101."""
import json
from itertools import combinations
from math import comb, isqrt

from sixteen import check, neighbour


def clique(p, b):
    m = (b + b*b + b**3) % p
    branch = [(a, b*a*a % p, m*a**4 % p) for a in range(p)]
    middle = set()
    for a, x in combinations(range(p), 2):
        t = b*(a+x) % p
        v = neighbour(branch[a], t, p)
        check(v == neighbour(branch[x], t, p))
        check(v[:2] == (t, b*a*x % p))
        middle.add(v)
    check(len(middle) == comb(p, 2))
    return len(middle)


if __name__ == "__main__":
    counts = {}
    for p in range(5, 102, 4):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        roots = [b for b in range(p) if (1+2*b+2*b*b) % p == 0]
        check(len(roots) == 2)
        counts[p] = {b: clique(p, b) for b in roots}
    print(json.dumps(counts, indent=2))
