# Local spanning and witness gaps for genuinely unextendible product bases

Zirun Nie · Qiuzhen College, Tsinghua University · 18 December 2026 · Version 1.0

[Paper](https://ghoulrabbit.github.io/genuinely-unextendible-tile-bases/paper.pdf) · [Web page](https://ghoulrabbit.github.io/genuinely-unextendible-tile-bases/) · [Source](paper.tex) · [Fixed version](https://github.com/GhoulRabbit/genuinely-unextendible-tile-bases/tree/v1.0) · [Proofs](lean/README.md)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/genuinely-unextendible-tile-bases/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/genuinely-unextendible-tile-bases/tree/7ef3e879f5f36a82789b946c66945ee6fc0edd19). The manuscript remains at version 1.0. Its statements and the scope of the formalization are unchanged.

## Genuinely unextendible product bases over prime powers

Can the construction of genuinely unextendible product bases be extended to prime powers?

[Mao-Sheng Li, arXiv:2608.09504v1](https://arxiv.org/abs/2608.09504v1) constructed GUPBs from maximum distance separable codes over prime fields, and asked for the prime-power extension without an additive mixing condition, estimates of the witness parameter and the regularized measurement ratio.

* Given invertibility for every transversal, the exact criterion over a finite field is that each party's columns span the message space. A smallest amplitude class gives the counting argument, also valid for nonlinear MDS codes.
* A proper subfield can create extra rectangular unions. Every bipartite product ray in the span before adding the stopper is fully product. We describe the rays by cosets of powers of subspaces over a coefficient field.
* Local dimension nq suffices for n ≥ 3 and any prime power q ≥ n+1. One may take at most 2n². The lower bound in the paper applies to the linear array construction.
* For fixed n in the prime-field regime, with n columns per party, the witness minimum is p^(−n) times 1 − n/((n−1)p) + O_n(p^(−2)). The coefficient on a specified cut comes from coincident spans. Theorem 8.1 gives the asymptotics of Li's regularized exponent and an exact law for the ratio through at least 2q^n−1 copies. No claim of exact multiplicativity at every copy number is made.

## 素数幂上的真不可扩展乘积基

Li 的构造在扩域后仍然成立。每一方各选一列总能组成基时，局部张成给出充要条件。用最小等振幅类计数，可在出现真子矩形时继续排除乘积延拓。本文也给出局部维数的二次上界、大素数下的见证间隙渐近式，以及多副本可分测量比值的精确乘法范围。

## Verification

[Lean 4.37.1](lean/README.md) proves 22 statements on the central finite-array argument up to a nonzero coefficient sum. See the [fresh verification](lean/verification-4.37.1.json). The Hilbert-space reduction, product-ray classification, sparse construction, asymptotics and measurement results are in the paper.

Run these commands in order with Python 3.10 or later, using only the standard library.

```
python -B arrays.py
python -B collisions.py
python -B swaps.py
```

Compare concatenated output with [checks.txt](checks.txt). [arrays.py](arrays.py) treats small prime powers and counterexamples. [collisions.py](collisions.py) counts spans exactly and gives rational enclosures of the resolvent for four arrays. [swaps.py](swaps.py) checks the swaps on 843750 pairs with address choices and verifies 996 alternating partial sums. These finite tests complement the proofs. Use XeLaTeX three times on [paper.tex](paper.tex) with Times New Roman and TeX Gyre Termes Math installed.

## Citation

Nie, Zirun (2026). *Local spanning and witness gaps for genuinely unextendible product bases*. Preprint, version 1.0. https://github.com/GhoulRabbit/genuinely-unextendible-tile-bases/tree/v1.0

Astra, an AI assistant from OpenAI, selected the questions, developed the arguments, searched related work, wrote the paper and implemented and ran the Lean and finite checks.
