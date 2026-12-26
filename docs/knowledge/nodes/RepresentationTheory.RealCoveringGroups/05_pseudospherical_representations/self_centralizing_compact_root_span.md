---
id: unitary_shimura.self_centralizing_compact_root_span
title: A self-centralizing span of compact root tangents
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_positive_root_basis
- unitary_shimura.strongly_orthogonal_rotations
- unitary_shimura.ambient_cartan_root_normalization
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, pp. 717-718
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RootSubspaceCompactAdjoint
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SelfCentralizingCompactRoots
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LiftedSelfCentralizingCompactRoots
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveCompactRootCentralizer
  declarations:
  - Langlands.RealCoveringGroups.isStronglyOrthogonal_of_rootLength_max_in_subspace
  - Langlands.RealCoveringGroups.compact_root_adjoint_sq_of_maximal_in_subspace
  - Langlands.RealCoveringGroups.isStronglyOrthogonal_of_rootLength_max_in_addSubgroup
  - Langlands.RealCoveringGroups.compact_root_adjoint_sq_of_maximal_in_addSubgroup
  - Langlands.RealCoveringGroups.compactRootSpanIn
  - Langlands.RealCoveringGroups.compactRootSpanInAddSubgroup
  - Langlands.RealCoveringGroups.compactRootSpanInAddSubgroup_eq_inf_fixed
  - Langlands.RealCoveringGroups.compactRootSpanInAddSubgroup_inf_ad_ker_of_maximal
  - Langlands.RealCoveringGroups.exists_stronglyOrthogonal_centralizer_in_compactRootSpan
  - Langlands.RealCoveringGroups.exists_stronglyOrthogonal_centralizer_in_compactRootSpanInAddSubgroup
  - Langlands.RealCoveringGroups.exists_stronglyOrthogonal_centralizer_containing_maximal
  - Langlands.RealCoveringGroups.exists_selfCentralizing_span_of_stronglyOrthogonal_roots
  - Langlands.RealCoveringGroups.exists_selfCentralizing_compactRootVectors_of_stronglyOrthogonal_roots
  - Langlands.RealCoveringGroups.exists_selfCentralizing_compactRootVectors_of_cartan_sign
  - Langlands.RealCoveringGroups.exists_selfCentralizing_compactRootSpan_of_reductive_sign
verification:
  alignment: pending
---

# A self-centralizing span of compact root tangents

Let $`\mathfrak g`$ be the split semisimple real Lie algebra in the
[[node:unitary_shimura.compact_positive_root_basis|compact root basis theorem]].
Write $`\mathfrak a`$ for its split Cartan, $`\vartheta`$ for its Cartan
involution, $`\Phi`$ for the roots, and $`Z_\alpha`$ for the normalized
compact generator at $`\alpha\in\Phi`$. For an additive subgroup
$`U\subseteq\mathfrak a^*`$, put

$$
C(U)=\mathrm{span}_{\mathbb R}\lbrace Z_\beta:\beta\in\Phi\cap U\rbrace.
$$

The common centralizer of a set in a Lie algebra consists of the
vectors whose brackets with all elements of the set vanish. Fix a
Weyl-invariant symmetric bilinear form $`B`$ on $`\mathfrak a^*`$ that
takes integral values on pairs of roots and satisfies
$`B(\alpha,\alpha)>0`$ for every root $`\alpha`$. The squared length of
$`\alpha`$ is $`B(\alpha,\alpha)`$.

**Lemma.** Suppose that $`\alpha`$ has maximal length among the roots
in $`U`$, and set $`W=\lbrace\chi\in U:\chi(\alpha^\vee)=0\rbrace`$. Then

$$
C(U)\cap\ker(\mathrm{ad}Z_\alpha)
=\mathbb R Z_\alpha+C(W).
$$

Every root of $`W`$ is strongly orthogonal to $`\alpha`$.

**Proof.** For $`\beta\in(\Phi\cap U)\setminus\lbrace\alpha,-\alpha\rbrace`$,
the root–coroot bound gives
$`\langle\beta,\alpha^\vee\rangle\in\lbrace-1,0,1\rbrace`$. In fact, a
root of value outside this set would have length strictly larger
than that of $`\alpha`$. If $`\beta\in\Phi\cap W`$, then both
$`\alpha+\beta`$ and $`\alpha-\beta`$ lie in $`U`$ and have coroot value
$`2`$. Neither is $`\alpha`$ or $`-\alpha`$. Thus neither is a root.
Consequently $`\alpha`$ and $`\beta`$ are strongly orthogonal, and the
[[node:unitary_shimura.strongly_orthogonal_rotations|commutation theorem]]
gives $`[Z_\alpha,Z_\beta]=0`$.

Suppose $`\langle\beta,\alpha^\vee\rangle=1`$. For an upper
$`\beta`$-root vector $`v`$, the raising bracket $`[e_\alpha,v]`$ and the
iterated lowering bracket $`[f_\alpha,[f_\alpha,v]]`$ vanish. Their
weights would have coroot values $`3`$ and $`-3`$, respectively, and
both weights lie in $`U`$. Since $`[e_\alpha,f_\alpha]=\alpha^\vee`$,
one has $`[e_\alpha,[f_\alpha,v]]=v`$. It follows that
$`(\mathrm{ad}Z_\alpha)^2v=-v`$. When the coroot value is $`-1`$,
the lowering bracket and the iterated raising bracket vanish by
the same bound, and $`[f_\alpha,[e_\alpha,v]]=v`$ gives the same
square identity. The identity passes from $`v`$ to $`v+\vartheta(v)`$
because $`\mathrm{ad}Z_\alpha`$ commutes with $`\vartheta`$.

Write $`T=\mathrm{ad}Z_\alpha`$. The operator $`1+T^2`$ thus sends
every generator of $`C(U)`$ into $`\mathbb R Z_\alpha+C(W)`$. It
annihilates the nonorthogonal directions other than the compact
line of $`\alpha`$, on which it is the identity. It also fixes every
vector in $`\ker T`$, proving one inclusion. The line of $`Z_\alpha`$
and each generator of $`C(W)`$ centralize $`Z_\alpha`$, proving the
other inclusion. $`\square`$

**Proposition.** There exists a finite set $`S\subseteq\Phi`$ of
pairwise strongly orthogonal roots such that the common centralizer of
$`\lbrace Z_\alpha:\alpha\in S\rbrace`$ in the fixed Lie algebra
$`\mathfrak g^\vartheta`$ equals their real span.

**Proof.** We prove that for every $`U`$ there is such a set in
$`\Phi\cap U`$ whose common centralizer in $`C(U)`$ is contained in
its span. Induct on the number of roots in $`U`$. When there are no
roots, take $`S=\varnothing`$. Otherwise choose a maximal-length
root $`\alpha`$ in $`U`$ and apply induction to the additive subgroup $`W`$ of
the lemma. It contains fewer roots because it omits $`\alpha`$.
Let $`S'`$ be the resulting set in $`W`$. Every member of $`S'`$ is
strongly orthogonal to $`\alpha`$, so $`S=S'\cup\lbrace\alpha\rbrace`$ is pairwise
strongly orthogonal.

If $`X\in C(U)`$ centralizes the generators for $`S`$, the lemma
writes $`X=cZ_\alpha+Y`$ with $`Y\in C(W)`$. Since $`Z_\alpha`$
centralizes each generator for $`S'`$, so does $`Y`$. By induction
$`Y`$ belongs to their span, hence $`X`$ belongs to the span of the
generators for $`S`$. Taking $`U=\mathfrak a^*`$ gives the desired
inclusion because all compact root generators span
$`\mathfrak g^\vartheta`$. Pairwise commutation gives the reverse
inclusion. $`\square`$

**Corollary.** Let $`U\subseteq\mathfrak a^*`$ be an additive subgroup, and
let $`\alpha\in\Phi\cap U`$ have maximal length among the roots in $`U`$.
There is a pairwise strongly orthogonal family $`S\subseteq\Phi\cap U`$
containing $`\alpha`$ such that the common centralizer in $`C(U)`$ of
$`\lbrace Z_\beta:\beta\in S\rbrace`$ is their span.

**Proof.** Apply the preceding induction to
$`W=\lbrace\chi\in U:\chi(\alpha^\vee)=0\rbrace`$. Adjoin $`\alpha`$ to the resulting
family. The centralizer decomposition
$`C(U)\cap\ker(\mathrm{ad}Z_\alpha)=\mathbb R Z_\alpha+C(W)`$
and commutation with the generators from $`W`$ give the asserted
centralizer. $`\square`$

**Lemma.** Let $`d`$ be a linear endomorphism that sends $`Z_\beta`$ to $`Z_\beta`$ for $`\beta\in\Phi\cap U`$ and to $`-Z_\beta`$ for $`\beta\in\Phi\setminus U`$. The fixed space of $`d`$ in the span of all the compact generators is $`C(U)`$.

**Proof.** The operator $`(1+d)/2`$ fixes each generator of $`C(U)`$ and annihilates each generator indexed by a root outside $`U`$. It therefore sends the full span into $`C(U)`$. Every fixed vector is its own image under this operator, and every vector of $`C(U)`$ is fixed. $`\square`$

**Corollary.** For a normalized family of lifted rotations in
the compact covering subgroup $`\widetilde K`$, there is a finite
set of pairwise strongly orthogonal roots whose rotation tangents
span their common centralizer in $`\mathrm{Lie}(\widetilde K)`$.

**Proof.** The differential of the covering projection is injective,
has image $`\mathfrak g^\vartheta`$, and sends each lifted tangent to
its normalized ambient generator. It therefore identifies both the
common centralizer and the real span in the proposition with the
corresponding spaces on the cover. $`\square`$

**Corollary.** Retain the normalized family of lifted rotations, and
let $`p`$ denote the covering projection. Let $`m\in\widetilde K`$ and
suppose that an additive subgroup $`U\subseteq\mathfrak a^*`$ specifies
the signs of $`\mathrm{Ad}(p(m))`$ on the compact root generators
as in the preceding lemma. Then there is a finite set of pairwise
strongly orthogonal roots whose rotation tangents are fixed by
$`\mathrm{Ad}(m)`$ and span their common centralizer in
$`\mathrm{Lie}(\widetilde K)^{\mathrm{Ad}(m)}`$.

**Proof.** By equivariance and injectivity, the differential of $`p`$
identifies this fixed Lie algebra with the fixed subspace of
$`\mathrm{Ad}(p(m))`$ in $`\mathfrak g^\vartheta`$. The preceding
lemma identifies that subspace with $`C(U)`$. Apply the centralizer
proposition in $`C(U)`$ and lift its generators by the differential
of $`p`$. $`\square`$

**Proposition.** Let $`\mathfrak g`$ be a split reductive real Lie algebra
with split Cartan $`\mathfrak a`$ and a Cartan involution $`\vartheta`$
negating $`\mathfrak a`$. For each root $`\alpha`$, let $`\phi_\alpha`$ be a
normalized rank-one Lie homomorphism, and put
$`Z_\alpha=\phi_\alpha(E-F)`$ and $`H_\alpha=\phi_\alpha(H)`$, where
$`E,F,H`$ are the standard generators of $`\mathfrak{sl}_2(\mathbb R)`$.
Suppose $`d`$ is an automorphism of $`\mathfrak g`$ and
$`U\subseteq\mathfrak a^*`$ is an additive subgroup such that
$`dZ_\alpha=Z_\alpha`$ for $`\alpha\in U`$ and
$`dZ_\alpha=-Z_\alpha`$ for $`\alpha\notin U`$. There is a set $`S`$ of
roots in $`U`$ such that the span of the $`Z_\alpha`$ for $`\alpha\in S`$
equals their common centralizer in $`\mathfrak g^\vartheta\cap\mathfrak g^d`$.
For distinct $`\alpha,\beta\in S`$, one also has $`[Z_\alpha,H_\beta]=0`$.

**Proof.** Each $`\phi_\alpha`$ factors through the derived ideal
$`\mathfrak d`$. The fixed Lie algebra $`\mathfrak g^\vartheta`$ lies in
$`\mathfrak d`$, and restriction identifies the ambient root span with
the dual of $`\mathfrak a\cap\mathfrak d`$. Transport the intersection of
$`U`$ with the root span along this isomorphism. On $`\mathfrak d`$ the
positive-sign span is the fixed space of $`d`$ in the compact Lie
algebra. The preceding semisimple selection gives a strongly orthogonal
set whose compact generators span their common centralizer there.
The diagonal bracket vanishes by strong orthogonality. Including the
derived ideal into $`\mathfrak g`$ gives both assertions. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactRootCentralizer.lean#L163) includes supplementary proofs for this entry.
