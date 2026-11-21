---
id: unitary_shimura.compact_coinduction_exactness
title: Exactness in the Compact Realization of Parabolic Induction
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.smooth_locally_finite_part
  - unitary_shimura.smooth_locally_finite_intertwiner_lifting
  - unitary_shimura.smooth_compact_realization
  - unitary_shimura.smooth_induced_compact_action
  - unitary_shimura.distinguished_type_subquotient
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInducedSimpleSubquotient
  declarations:
    - Langlands.RealCoveringGroups.coinducedIntertwiningEquiv
    - Langlands.RealCoveringGroups.smoothCompactCoinducedIntertwiningEquiv
    - Langlands.RealCoveringGroups.coindMap_surjective_on_smoothLocallyFinitePart
    - Langlands.RealCoveringGroups.smoothLocallyFinitePartMap_coind_surjective
    - Langlands.RealCoveringGroups.smoothLocallyFinitePartMap_coind_range_ker
    - Langlands.RealCoveringGroups.smoothLocallyFinitePart_coind_eq_smoothFiniteCoinduced
    - Langlands.RealCoveringGroups.restrictSmoothLocallyFiniteCoinducedEquiv
    - Langlands.RealCoveringGroups.smoothLocallyFinitePartMap_coind_parabolic_surjective
    - Langlands.RealCoveringGroups.exists_equiv_distinguished_compactInduced_of_jointMaps
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Passage from principal series to the induced distinguished constituents, Section 8, pp. 724–725
---

# Exactness in the Compact Realization of Parabolic Induction

Let \(i:C\to K\) be a homomorphism of groups, and let \(V\) be a complex
representation of \(C\). Write \(\mathcal F_i(V)\) for the space of
functions \(f:K\to V\) satisfying \(f(i(c)k)=c\cdot f(k)\) for all
\(c\in C\) and \(k\in K\). The action of \(K\) is right translation.
If \(K\) is a real Lie group, write \(\mathcal F_i(V)_{\mathrm{sf}}\)
for its [[node:unitary_shimura.smooth_locally_finite_part|smooth locally finite part]].

**Proposition.** For every complex \(K\)-representation \(U\), evaluation
at \(1\) identifies
\[
\operatorname{Hom}_K(U,\mathcal F_i(V))\simeq
\operatorname{Hom}_C(U|_C,V).
\]
If \(U\) is finite dimensional and smooth, the same assertion holds with
\(\mathcal F_i(V)_{\mathrm{sf}}\) in place of \(\mathcal F_i(V)\).
For every \(C\)-intertwiner \(q:V\to W\), the kernel of the map induced
by \(q\) on the smooth locally finite parts is
\(\mathcal F_i(\ker q)_{\mathrm{sf}}\). If \(C\) is a compact real Lie
group, \(i\) is smooth, \(V\) is smooth locally finite, and \(q\) is
surjective, the induced map is surjective.

**Proof.** The inverse of evaluation sends an intertwiner \(a:U|_C\to V\)
to the map \(u\mapsto(k\mapsto a(k\cdot u))\). If \(U\) is smooth and
finite dimensional, its image lies in the smooth locally finite part.
The kernel assertion follows by considering values at each \(k\in K\).
The inclusion of the pointwise kernel reflects membership in the smooth
locally finite part because it is an injective intertwiner.

Let \(f\in\mathcal F_i(W)_{\mathrm{sf}}\) and choose a finite-dimensional
smooth \(K\)-subrepresentation \(U\) containing \(f\). Evaluation at
\(1\) gives a \(C\)-intertwiner \(U|_C\to W\).
By [[node:unitary_shimura.smooth_locally_finite_intertwiner_lifting|compact equivariant lifting]],
it lifts across \(q\) to a \(C\)-intertwiner \(U|_C\to V\).
Frobenius reciprocity sends this lift to a map
\(U\to\mathcal F_i(V)_{\mathrm{sf}}\). Its value at \(f\) maps to
\(f\) under the map induced by \(q\). \(\square\)

**Corollary.** Suppose \(P,K\) are subgroups of \(G\) with \(G=PK\).
Let \(C=P\cap K\), with inclusion \(i:C\hookrightarrow K\).
For every \(P\)-representation \(V\), restriction to \(K\) identifies
the smooth locally finite part for the right \(K\)-action on the
left \(P\)-equivariant functions on \(G\) with
\(\mathcal F_i(V|_C)_{\mathrm{sf}}\).
Consequently the preceding surjectivity assertion also holds for
equivariant functions on \(G\) under its hypotheses on \(C\) and \(V|_C\).
For finite-dimensional normed \(V\), the compact space consists exactly
of the smooth equivariant functions with finite-dimensional span of
their \(K\)-translates.

**Proof.** Restriction and equivariant extension identify the two
unrestricted spaces under the right \(K\)-action. An isomorphism
preserves and reflects smooth local finiteness, and restriction commutes
with applying \(q\) to the values. This proves the first two assertions.
For the last assertion, evaluation of a smooth finite-dimensional orbit
at \(1\) gives a smooth function on \(K\). Conversely, the span of the
translates of a smooth compact-finite function is finite dimensional.
Point evaluations followed by scalar linear functionals separate this
span, and a finite set of such functionals spans its dual. Its orbit
maps are smooth in these coordinates. \(\square\)

**Proposition.** Suppose $C$ is a compact real Lie group and $i$ is
smooth. Let $S,V,Q$ be complex representations of $C$, with $S$
smooth locally finite. Suppose there are an injective intertwiner
$j\colon S\to V$ and a surjective intertwiner $q\colon S\to Q$.
Write $I(X)=\mathcal F_i(X)_{\mathrm{sf}}$ for each coefficient $X$.
Suppose the three induced spaces carry actions of a complex Lie
algebra $\mathfrak g$ and that the pointwise maps $I(j)$ and $I(q)$
commute with these actions. Let $W$ carry actions of $K$ and
$\mathfrak g$, and suppose $I(V)$ embeds in $W$ by a map commuting
with both actions. Let $U$ be a finite-dimensional smooth
$K$-representation for which $W$ has a distinguished simple
subquotient in the sense of
[[node:unitary_shimura.distinguished_type_subquotient|distinguished subquotient uniqueness]].
Say that a representation of both $K$ and $\mathfrak g$ is jointly
irreducible if it is nonzero and its only subspaces invariant under
both actions are zero and the whole space. If $I(Q)$ is jointly irreducible and
$\operatorname{Hom}_C(U|_C,Q)\ne0$, then $I(Q)$ is isomorphic to that
distinguished subquotient of $W$ as a representation of both $K$
and $\mathfrak g$.

**Proof.** The map $I(j)$ is injective by pointwise evaluation, and
$I(q)$ is surjective by compact equivariant lifting. The composite
$I(S)\hookrightarrow I(V)\hookrightarrow W$ identifies $I(S)$ with
a subspace stable under both actions, so $I(Q)$ is a simple
subquotient of $W$. Frobenius reciprocity gives
$\operatorname{Hom}_K(U,I(Q))\ne0$. Distinguished subquotient
uniqueness supplies the required isomorphism. $\square$
