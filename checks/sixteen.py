"""Incidence checks and verification of the printed fifteen-centre certificate."""

from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
import json


def check(condition):
    if not condition:
        raise ValueError("failed check")


def neighbour(vertex, t, q):
    a, b, c = vertex
    return t, (a*t-b) % q, (a*t*(a*a+a*t+t*t)-c) % q


def all_triples():
    q = 7
    vertices = list(product(range(q), repeat=3))
    index = {v: i for i, v in enumerate(vertices)}
    adj = [[index[neighbour(v, t, q)] for t in range(q)] for v in vertices]
    n = len(vertices)
    check(all(len(set(row)) == q and all(i in adj[j] for j in row)
              for i, row in enumerate(adj)))
    # In colex order, the index of a<b<c is a + C(b,2) + C(c,3).
    pairs = [comb(i, 2) for i in range(n)]
    triples = [comb(i, 3) for i in range(n)]
    counts = bytearray(comb(n, 3))
    examples = {}
    maxima = Counter()
    for centre, row in enumerate(adj):
        rays = [[i for i in adj[j] if i != centre] for j in row]
        check(len(set().union(*rays)) == q*(q-1))
        for group in combinations(rays, 3):
            for triple in product(*group):
                a, b, c = sorted(triple)
                k = a + pairs[b] + triples[c]
                counts[k] += 1
                bases = vertices[a], vertices[b], vertices[c]
                kind = len({base[0] for base in bases})
                if counts[k] > maxima[kind]:
                    maxima[kind] = counts[k]
                    examples[kind] = bases
    check(sum(counts) == n*comb(q, 3)*(q-1)**3)
    check(max(counts) <= 15)
    for kind, bases in examples.items():
        witnesses = 0
        for i, row in enumerate(adj):
            if vertices[i] in bases:
                continue
            paths = [set(row).intersection(adj[index[v]]) for v in bases]
            witnesses += int(all(paths) and len(set().union(*paths)) == 3)
        check(witnesses == maxima[kind])
    return dict(vertices_per_part=n, edges=n*q, base_triples=len(counts),
                centres_per_triple=Counter(counts), incidences=sum(counts),
                maxima_by_distinct_a=maxima, examples=examples)


def negative_control():
    q = 67
    C = next(c for c in range(q) if (c*c+2) % q == 0)
    w = -(1+C) * pow(3, -1, q) % q
    check(all((c*c+1) % q for c in range(q)))
    bases = [(0, b, C*b*b % q) for b in range(q) if pow(b, 3, q) == 1]
    check(len(bases) == 3)
    taken, chosen = set(), []
    for x in range(1, q):
        z = ((w+w*w+w**3)*x**4 - pow(x, -2, q)) % q
        centre = (x, w*x*x % q, z)
        spokes = {neighbour(v, (w*x-v[1]*pow(x, -1, q)) % q, q)
                  for v in bases}
        check(len(spokes) == 3)
        check(all(neighbour(centre, j[0], q) == j for j in spokes))
        if taken.isdisjoint(spokes):
            chosen.append(x)
            taken.update(spokes)
    check(len(chosen) >= 17 and len(taken) == len(chosen)*3)
    return dict(C=C, w=w, bases=bases, accepted_x=chosen)


def read_certificate():
    text = (Path(__file__).resolve().parents[1] / "sixteen.tex").read_text(encoding="utf-8")
    check(text.count(r"\begin{verbatim}") == text.count(r"\end{verbatim}") == 1)
    certificate = text.split(r"\begin{verbatim}")[1].split(r"\end{verbatim}")[0]
    rows = certificate.strip().splitlines()
    names = ("f", "y", "z", "t1", "t2", "t3")
    values = []
    check(len(rows) == len(names))
    for name, row in zip(names, rows, strict=True):
        fields = row.split()
        check(len(fields) == 2 and fields[0] == name)
        digits = fields[1]
        check(len(digits) == (16 if name == "f" else 15))
        check(all(c in "0123456" for c in digits))
        values.append(tuple(map(int, digits)))
    return values


# F_7[X]/(f), coefficients in ascending order.
f, y, printed_z, *printed_parameters = read_certificate()


def add(*args):
    return tuple(sum(column) % 7 for column in zip(*args, strict=True))


def scale(c, u):
    return tuple(c*t % 7 for t in u)


def mul(u, v):
    w = [0]*29
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            w[i+j] += a*b
    for k in range(28, 14, -1):
        c = w[k] % 7
        for j, a in enumerate(f):
            w[k-15+j] -= c*a
    return tuple(t % 7 for t in w[:15])


one = (1,) + (0,)*14
x = (0, 1) + (0,)*13


def power(u, n):
    result = one
    while n:
        if n % 2:
            result = mul(result, u)
        u = mul(u, u)
        n //= 2
    return result


def sharpness():
    check(f[-1] == 1 and len(f) == 16)
    check(all(sum(c*pow(a, i, 7) for i, c in enumerate(f)) % 7
              for a in range(7)))
    check(power(x, 7**15) == x)
    # Degrees then lie in {3,5,15}. Without 15 all must be 3 or all 5.
    check(power(x, 7**3) != x and power(x, 7**5) != x)
    bases = [(4, 1, 1), (6, 6, 3), (5, 6, 6)]
    # F(a,t) over the extension field.
    def form(a, t):
        at = mul(a, t)
        return mul(at, add(mul(a, a), at, mul(t, t)))

    z_values, parameters = set(), []
    for a, b, c in bases:
        d = add(x, scale(-a, one))
        t = mul(add(y, scale(-b, one)), power(d, 7**15-2))
        check(add(mul(d, t), scale(b, one)) == y)
        z_values.add(add(scale(c, one), form(x, t),
                         scale(-1, form(scale(a, one), t))))
        parameters.append(t)
    check(len(z_values) == 1)
    check(z_values == {printed_z} and parameters == printed_parameters)
    # Check all 45 intervening vertices, including across centres.
    vertices = set()
    for t, (a, b, c) in zip(parameters, bases, strict=True):
        for _ in range(15):
            p = add(scale(a, t), scale(-b, one))
            r = add(form(scale(a, one), t), scale(-c, one))
            vertices.add((t, p, r))
            t = power(t, 7)
    check(len(vertices) == 45)
    return dict(f=f, bases=bases, y=y, z=z_values.pop(),
                t=parameters, distinct_intermediaries=len(vertices))


if __name__ == "__main__":
    print(json.dumps(dict(F7=all_triples(), F67=negative_control(),
                          F7_15=sharpness()), sort_keys=True, indent=2))
