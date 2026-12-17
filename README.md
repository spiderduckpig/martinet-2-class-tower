# Martinet’s question on 2-class towers of imaginary quadratic fields

The imaginary quadratic field $K=\mathbf Q(\sqrt{-766227})$ has **2-class rank four and a finite Hilbert 2-class field tower**. The paper shows that the tower has length **exactly three**. The Lean proof verifies finiteness and the upper bound of three.

[Paper (PDF)](paper/martinet.pdf) · [LaTeX source](paper/martinet.tex) · [Lean statement and proof](Martinet.lean) · [Axiom audit](Audit.lean)

In [§7 of his 1978 paper](https://doi.org/10.1007/BF01389902), Jacques Martinet asked for the least integer $t$ such that every imaginary quadratic field of 2-class rank at least $t$ has an infinite tower. He gave $4\le t\le 5$. The example here excludes four. Together with the classical upper bound, this gives **$t=5$**.

## What Lean proves

The theorem `Martinet.counterexample` in [Martinet.lean](Martinet.lean) has no hypotheses. Its statement uses only standard Mathlib notions. It exhibits a number field $K$ and a field $E$ inside an algebraic closure of $K$ with the following properties.

* $K$ is a totally complex quadratic extension of the rationals, contains a square root of $-766227$, and has signed discriminant $-766227$.
* If $A$ is the ordinary ideal class group of $K$, then $|A/A^2|=16$. The quotient is a vector space over $\mathbf F_2$, so it has dimension four. Since $A$ is finite, the kernel of squaring also has order 16. This agrees with Martinet's definition on p. 66. [Rank.lean](Martinet/Rank.lean) proves the kernel count directly.
* $E/K$ is finite and Galois with a 2-group as Galois group. It is unramified at every finite prime, including all primes above 2. There are no real places to check. Its third derived subgroup is trivial.
* Every finite unramified Galois extension of $K$ of 2-power degree in that algebraic closure lies in $E$.

The companion theorem `Martinet.field_result` proves the vector space dimension and finiteness of the compositum itself for every model of this quadratic field.

To see why this settles the tower question, start with $K_0=K$ and take $K_{i+1}$ to be the maximal unramified abelian 2-extension of $K_i$. At each step uniqueness gives invariance under conjugation over $K$. Degrees multiply and unramifiedness is transitive. Thus every $K_i$ is Galois over $K$ and lies in $E$. Conversely the three successive derived subgroups of $\operatorname{Gal}(E/K)$ cut out a chain of abelian 2-extensions ending in $E$. Composing each step with the corresponding $K_i$ preserves unramifiedness and abelianity, so $E\subseteq K_3$. Hence $K_3=K_4=E$.

The formal result covers the single discriminant above and gives an upper bound on the length. The rank-five theorem is classical. The paper gives additional arguments for the strictness of the third step, the full Sylow subgroup, an infinite family, density, the structure of the tower group and further residue patterns. Those results are outside the Lean theorem. The separate question about discriminant $-5460$ remains open in this work.

## How the proof works

1. **The class rank.** [Field](Martinet/Field.lean), [RankRing](Martinet/RankRing.lean) and [RankDiscr](Martinet/RankDiscr.lean) construct the field and determine its discriminant. [RankIdeal](Martinet/RankIdeal.lean) and [Rank](Martinet/Rank.lean) give a bijection from the positive divisors of $7161=3\cdot7\cdot11\cdot31$ to the classes killed by squaring. [RankFinrank](Martinet/RankFinrank.lean) turns the count into a dimension.
2. **Five involutions.** For an arbitrary finite unramified Galois 2-extension of $K$, [Envelope](Martinet/Envelope.lean) passes to a rational Galois closure after adjoining five radicals. The primes in cyclic order are $31,7,107,11,3$. [RootInertia](Martinet/RootInertia.lean) and [Generation](Martinet/Generation.lean) give five inertia involutions generating the resulting finite Galois group over the rationals. [RootFrobenius](Martinet/RootFrobenius.lean) computes the off-diagonal quadratic symbols. In each row, precisely the next two entries are nonsquares. The resulting Frobenius lift commutes with its inertia generator. [RootConjugation](Martinet/RootConjugation.lean) gives the involution changing all five signs.
3. **The commutator calculation.** In the lower central quotients the local relations identify $[x_i,x_{i+1}]$ with $[x_i,x_{i+2}]$ in degree two. [GroupTable](Martinet/GroupTable.lean) reduces the degree-three brackets to five squares and one further class. [Group](Martinet/Group.lean) proves that both squaring and bracketing with complex conjugation map degree three onto degree four. [GroupLift](Martinet/GroupLift.lean) lifts through the nilpotent group. Every element of the fourth lower central subgroup is a commutator with complex conjugation and is therefore inverted by it. That subgroup is abelian. This bounds the derived length by three.
4. **From finite quotients to a finite tower.** [Abelian](Martinet/Abelian.lean) descends the surjective global Artin map through the ordinary class group over any totally complex base with trivial finite inertia in the extension. [TowerBound](Martinet/TowerBound.lean) uses the resulting degree bound and composita to obtain a greatest finite layer at each fixed derived length. [Tower](Martinet/Tower.lean) supplies the bound unconditionally. [Unramified](Martinet/Unramified.lean) relates inertia to unramifiedness of the rings of integers.

The residue pattern and the prime progression containing this example appear in [V. Y. Wang, Remark 4.4 and Example 4.5](https://arxiv.org/abs/1508.06552). The paper explains the change of row convention. For the distinct example of discriminant $-5460$, see [Boston and J. Wang](https://arxiv.org/abs/1710.10681).

## Reproducing the verification

Use [elan](https://github.com/leanprover/elan) with the checked-in `lean-toolchain`, Lean 4.35.0-rc2. The [Lake manifest](lake-manifest.json) pins Mathlib at [0653561](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55) and fixes all transitive package revisions.

In a fresh checkout, run the following from the repository root. Setting the worker count to one reduces peak memory. The first command after the export obtains the upstream cache. All project modules, including the class field theory sources, are built from source.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake --no-cache build +Challenge +Solution
lake env lean -j1 Audit.lean
lake env leanchecker --fresh -v Solution
```

The audit prints the complete statement and lists the transitive axioms. For `Martinet.counterexample` they are exactly `propext`, `Classical.choice` and `Quot.sound`. The final command replays the proof and its imports in a fresh kernel. Some imported sources produce compatibility and deprecation warnings. The proof uses no admitted steps, extra axioms or native evaluation shortcuts.

The [paper build instructions](paper/README.md) are separate. The Lean development is self-contained apart from the pinned dependencies and runs without a TeX installation.

## Independent comparison

[Challenge.lean](Challenge.lean) gives the mathematical statement using only Mathlib. It contains one deliberate `sorry` where Comparator expects the proof to be supplied separately. No proof module imports the specification. [Solution.lean](Solution.lean) supplies the proof of the identical proposition as `Martinet.rank_four_finite_tower` by applying `Martinet.counterexample`. The [Comparator configuration](comparator.json) permits only the three standard axioms listed above.

This branch adds the comparison to the [standalone proof](https://github.com/spiderduckpig/martinet-2-class-tower/tree/main). The mathematical development and the paper are identical on both branches.

## Sources and license

The project is distributed under [Apache 2.0](LICENSE). The [notice](NOTICE) identifies the class field theory development of Naganori Yamaguchi and the Lean 4.35 port from Eric Naslund's project. The [checksums](third-party/yamaguchi/SHA256SUMS) cover precisely the imported subset.
