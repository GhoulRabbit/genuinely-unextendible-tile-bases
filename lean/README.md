# The coefficient sum of a product ray

Theorem `ProductTile.chart_no_extension` in [Chart.lean](Tile/Chart.lean) is the finite-array implication used for local spanning. Four modules give 22 theorems with a [fresh build and axiom report](verification.txt).

* [Fibres.lean](Tile/Fibres.lean) counts one amplitude level inside a set of free coordinates. Disjoint coordinate lines give the lower bound. Equality with the support size makes the amplitude constant there.
* [Recover.lean](Tile/Recover.lean) uses permutations of a single symbol and jointly injective readings to inject the opposite support into a power of a smallest level set. Applying both bounds gives a nonzero sum in characteristic zero.
* [Choose.lean](Tile/Choose.lean) restricts a local dual span and chooses independent readings indexed by the opposite set of parties.
* [Chart.lean](Tile/Chart.lean) obtains the required permutations and factor identities from the base chart, one-sided injectivity and an array factoring at every address pair.

The two nonempty index types are the sides of the cut. The alphabet is a finite field K. The coefficients take values in a commutative semiring R of characteristic zero with the stated cancellation and zero-divisor assumptions, which include the complex case. The chart assumes linear readings in base coordinates, standard readings at the base, injectivity of each side when the other side is fixed, and local spanning. In the [article](../paper.pdf) these follow by linear change of coordinates from transversal invertibility and the local hypothesis. The factorization hypothesis in Lean is for each computational coefficient, with the common scalar absorbed in one factor.

The formal conclusion concerns the sum only. The full Hilbert-space setup, equality as a Cartesian box, converse, subfield classification, constructions and quantitative results are treated in the article.

## Verification

Use Lean 4.19.0 and the pin in [lakefile.toml](lakefile.toml). From this directory run

```
lake update
lake exe cache get
lake env python verify.py --report local-verification.txt
```

For an existing build with the same mathlib compiled paths in LEAN_PATH, use `python verify.py --lean /path/to/lean --report local-verification.txt`. The [verifier](verify.py) copies just the sources to a temporary tree, compiles them, rejects warnings, and checks the axioms of every named theorem against propositional extensionality, quotient soundness and classical choice.
