# The coefficient sum of a product ray

Theorem `ProductTile.chart_no_extension` in [Chart.lean](Tile/Chart.lean) is the finite-array implication used for local spanning. Four modules give 22 theorems with a [fresh build and axiom report](verification-4.37.1.json).

* [Fibres.lean](Tile/Fibres.lean) counts one amplitude level inside a set of free coordinates. Disjoint coordinate lines give the lower bound. Equality with the support size makes the amplitude constant there.
* [Recover.lean](Tile/Recover.lean) uses permutations of a single symbol and jointly injective readings to inject the opposite support into a power of a smallest level set. Applying both bounds gives a nonzero sum in characteristic zero.
* [Choose.lean](Tile/Choose.lean) restricts a local dual span and chooses independent readings indexed by the opposite set of parties.
* [Chart.lean](Tile/Chart.lean) obtains the required permutations and factor identities from the base chart, one-sided injectivity and an array factoring at every address pair.

The two nonempty index types are the sides of the cut. The alphabet is a finite field K. The coefficients take values in a commutative semiring R of characteristic zero with the stated cancellation and zero-divisor assumptions, which include the complex case. The chart assumes linear readings in base coordinates, standard readings at the base, injectivity of each side when the other side is fixed, and local spanning. In the [article](../paper.pdf) these follow by linear change of coordinates from transversal invertibility and the local hypothesis. The factorization hypothesis in Lean is for each computational coefficient, with the common scalar absorbed in one factor.

The formal conclusion concerns the sum only. The full Hilbert-space setup, equality as a Cartesian box, converse, subfield classification, constructions and quantitative results are treated in the article.

## Lean 4.37.1

5 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

The following declaration now depends on `Classical.choice`.

* `ProductTile.mem_level`

21 previously checked axiom sets are unchanged.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/genuinely-unextendible-tile-bases/tree/7ef3e879f5f36a82789b946c66945ee6fc0edd19).
