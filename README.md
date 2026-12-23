# The Turán number of the one-subdivision of K(3,t) for t at least 16

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25580589.svg)](https://doi.org/10.5281/zenodo.25580589)

**Bernardo Quintero** · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X) · **DOI:** [`10.5281/zenodo.25580589`](https://doi.org/10.5281/zenodo.25580589) · **certXiv:** [certxiv:2612.00180](https://certxiv.org/abs/certxiv:2612.00180) · 23 December 2026

[Read the paper](sixteen.pdf) · [LaTeX source](sixteen.tex) · [Cite this work](CITATION.cff) · [Repository](https://github.com/king-tero/subdivision-k3t-sixteen)

For every fixed integer $t\ge16$, the one-subdivision of $K_{3,t}$ has extremal number of order $n^{4/3}$. The previous published sufficient threshold was 25.

For $q=7^{2m+1}$ the construction has $2q^3$ vertices and $q^4$ edges. Three distinct bases in the same part admit at most fifteen centres. The certificate over the field of order $7^{15}$ attains fifteen with 45 distinct intermediate vertices. This is sharp for this construction. The least sufficient $t$ in the general problem is open.

## Reproduce the finite checks

Run these commands in the repository root on Linux with Python 3.10 or newer. The checks use only the standard library.

```sh
sha256sum --strict -c SHA256SUMS
python3 -B verify.py
```

The driver compares each program's output with the corresponding JSON file in [checks](checks/). The expected summary is in [verify.log](verify.log). Running `python3 -BO verify.py` repeats the tests with Python optimizations enabled.

- `sixteen.py` reads all six strings in the certificate from `sixteen.tex`, checks the field and the 45 intermediaries, examines all base triples over the field of order seven and tests a failure in characteristic 67.
- `cliques.py` checks the subdivided complete graph for both roots of the relevant quadratic over each prime field of order at most 101 with $p\equiv1\pmod4$.

The proofs of the asymptotic results are in the paper. The programs check finite instances and arithmetic. There is no proof-assistant formalization.

## Build the paper

Use pdfLaTeX with the standard TeX Live packages for English, Latin Modern, AMS mathematics, microtype and hyperref. A separate output directory keeps the original PDF available for comparison.

```sh
mkdir -p build
export SOURCE_DATE_EPOCH=1797984000 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build sixteen.tex || exit 1
done
```

The bibliography is included in the source. A different TeX distribution can change the PDF bytes.

## Authorship and license

AI assisted with mathematical exploration, literature checks, programming and exposition. The author is responsible for the results and presentation.

The repository is distributed under the [Apache License 2.0](LICENSE).
