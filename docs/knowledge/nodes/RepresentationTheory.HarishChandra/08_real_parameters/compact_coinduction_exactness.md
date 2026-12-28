---
id: unitary_shimura.compact_coinduction_exactness
title: Exactness in the Compact Realization of Parabolic Induction
kind: proposition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.smooth_locally_finite_part
  - unitary_shimura.smooth_locally_finite_intertwiner_lifting
  - unitary_shimura.smooth_compact_realization
  - unitary_shimura.smooth_induced_compact_action
  - unitary_shimura.distinguished_type_subquotient
lean:
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactCoinductionExactness
  declarations:
    - Langlands.RealCoveringGroups.coinducedIntertwiningEquiv
    - Langlands.RealCoveringGroups.smoothCompactCoinducedIntertwiningEquiv
    - Langlands.RealCoveringGroups.smoothLocallyFinitePart_coind_eq_smoothFiniteCoinduced
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Passage from principal series to the induced distinguished constituents, Section 8, pp. 724–725
---

# Exactness in the Compact Realization of Parabolic Induction

Let $`i:C\to K`$ be a group homomorphism. For a complex $`C`$-representation $`V`$, write $`\mathcal F_i(V)`$ for the space of functions satisfying $`f(i(c)k)=c\cdot f(k)`$, with right translation by $`K`$.
If $`K`$ is a real Lie group, write $`I(V)`$ for the
[[node:unitary_shimura.smooth_locally_finite_part|smooth locally finite part]] of this space.

**Proposition (reciprocity and exactness).** For every complex $`K`$-representation $`U`$, evaluation at
$`1`$ identifies $`\mathrm{Hom}_K(U,\mathcal F_i(V))`$ with $`\mathrm{Hom}_C(U|_C,V)`$. If $`U`$
is finite dimensional and smooth, one may replace $`\mathcal F_i(V)`$ by $`I(V)`$. For every
$`C`$-intertwiner $`q:V\to W`$, $`\ker I(q)=I(\ker q)`$ under the pointwise inclusion. If $`C`$ is a compact
real Lie group, $`i`$ is smooth, $`V`$ is smooth locally finite, and $`q`$ is surjective, then $`I(q)`$ is
surjective.

**Proof.** The inverse of evaluation sends $`a`$ to $`u\mapsto(k\mapsto a(k\cdot u))`$. A
finite-dimensional smooth source has smooth locally finite image. Injective intertwiners reflect
smooth local finiteness on their images, so the kernel is determined pointwise. For surjectivity,
choose a finite-dimensional smooth $`K`$-subrepresentation $`U`$ containing a prescribed $`f\in I(W)`$. By
[[node:unitary_shimura.smooth_locally_finite_intertwiner_lifting|compact equivariant lifting]], its
evaluation map $`U|_C\to W`$ lifts through $`q`$. Reciprocity extends that lift to $`U\to I(V)`$, whose
value on $`f`$ is a preimage of $`f`$. $`\square`$

**Corollary (restriction to the compact subgroup).** Suppose $`G=PK`$, $`C=P\cap K`$, and $`V`$ is a
$`P`$-representation. Restriction identifies the smooth locally finite part for right $`K`$-translation
on left $`P`$-equivariant functions on $`G`$ with $`I(V|_C)`$. Surjectivity thus carries over under the
hypotheses above. For finite-dimensional normed coefficients, smooth local finiteness means
precisely that the function is smooth and its $`K`$-translates span a finite-dimensional space.

**Proof.** Covariance extends $`f|_K`$ by $`f(pk)=p\cdot f(k)`$, and $`C`$-equivariance makes this well
defined. Restriction commutes with translations and morphisms of coefficients. Evaluation of a
smooth finite-dimensional orbit gives a smooth function. Conversely, on the finite-dimensional span
of the translates, point evaluations followed by coefficient functionals separate vectors. Finitely
many give linear coordinates, in which all orbit maps are smooth. $`\square`$

**Corollary (a distinguished subquotient).** Retain the compactness and smoothness hypotheses on $`C`$
and $`i`$. Suppose $`S`$ is smooth locally finite for $`C`$, $`j:S\hookrightarrow V`$ and
$`q:S\twoheadrightarrow Q`$ are equivariant, and the spaces $`I(S),I(V),I(Q)`$ carry actions of a
complex Lie algebra $`\mathfrak g`$ intertwined by $`I(j),I(q)`$. Suppose $`I(V)`$ embeds in a
representation $`W`$ for both actions. Let $`U`$ be a finite-dimensional smooth representation of $`K`$
determining a [[node:unitary_shimura.distinguished_type_subquotient|unique simple subquotient]] of
$`W`$. If $`I(Q)`$ is nonzero with no proper nonzero subspace stable under both actions and
$`\mathrm{Hom}_C(U|_C,Q)\ne0`$, then $`I(Q)`$ is that subquotient up to isomorphism.

**Proof.** The pointwise inclusion embeds $`I(S)`$ in $`W`$, and exactness identifies $`I(Q)`$ as its
quotient. Reciprocity gives $`\mathrm{Hom}_K(U,I(Q))\ne0`$. The asserted uniqueness identifies
this simple subquotient. $`\square`$

The earlier Lean edition contains supporting arguments in [`CompactInducedSimpleSubquotient.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactInducedSimpleSubquotient.lean#L72).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/compact_coinduction_exactness.md) includes supplementary proofs for this entry.
