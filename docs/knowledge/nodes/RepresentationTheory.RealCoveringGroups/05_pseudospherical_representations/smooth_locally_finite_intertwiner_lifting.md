---
id: unitary_shimura.smooth_locally_finite_intertwiner_lifting
title: Exactness of compact multiplicity spaces
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_intertwiner_lifting
- unitary_shimura.finite_smooth_subrepresentation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteIntertwinerLifting
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityExactness
  declarations:
  - Langlands.RealCoveringGroups.exists_intertwining_lift_of_smoothFinite
  - Langlands.RealCoveringGroups.isSemisimpleRepresentation_of_smoothFinite
  - Langlands.RealCoveringGroups.exists_intertwining_lift_of_smoothLocallyFinite
  - Langlands.RealCoveringGroups.finrank_intertwiningMap_eq_add_of_smoothLocallyFinite
  - Langlands.RealCoveringGroups.intertwiningMap_equiv_postcompRange_of_smoothLocallyFinite
verification:
  alignment: pending
---

# Exactness of compact multiplicity spaces

**Lemma.** Let \(K\) be a compact Hausdorff Lie group. Let \(U,S,T\)
be finite-dimensional complex representations, with the actions on
\(U\) and \(S\) smooth. Suppose that \(q:S\to T\) and \(f:U\to T\)
are equivariant and that \(f\) has a linear lift through \(q\).
Then \(f\) has an equivariant lift through \(q\).

**Proof.** Equip the three spaces with finite-dimensional norms.
The orbit maps for \(U\) and \(S\) are continuous. In finite dimension
this implies continuity in the operator norm, since convergence on a
basis is equivalent to convergence in that norm. Apply
[[node:unitary_shimura.compact_intertwiner_lifting|Haar averaging of the linear lift]].
\(\square\)

**Corollary.** Every smooth finite-dimensional complex representation
of a compact Hausdorff Lie group is semisimple.

**Proof.** For an invariant subspace $S$ of $V$, the quotient action
on $V/S$ is smooth since each orbit map is obtained by applying the
quotient map to an orbit map in $V$. Apply the lemma to a linear
section of $V\to V/S$ and the identity on $V/S$. The image of the
resulting equivariant section is an invariant complement of $S$.
$\square$

**Theorem.** Let \(K\) be a compact Hausdorff Lie group, let \(U\) be a
finite-dimensional smooth complex \(K\)-representation, and let
\(q:V\to W\) be a surjective equivariant linear map. Suppose that \(V\)
is smooth locally finite. Then postcomposition by \(q\) maps
\(\operatorname{Hom}_K(U,V)\) onto \(\operatorname{Hom}_K(U,W)\).

**Proof.** Given \(f:U\to W\) equivariant, choose a linear lift
\(\ell:U\to V\). The images under \(\ell\) of the vectors of a basis of
\(U\) lie in one finite-dimensional smooth invariant subspace
\(S\leq V\). Thus \(\ell(U)\subseteq S\) and \(f(U)\subseteq q(S)\).
Apply the lemma to the maps with target \(q(S)\), and compose the
resulting lift with \(S\hookrightarrow V\). \(\square\)

**Corollary.** Under the hypotheses of the theorem, if
\(\operatorname{Hom}_K(U,V)\) is finite dimensional, then
\[
\dim\operatorname{Hom}_K(U,V)
=
\dim\operatorname{Hom}_K(U,\ker q)
+\dim\operatorname{Hom}_K(U,W).
\]

**Proof.** The kernel of postcomposition is precisely the space of
intertwining maps with image contained in \(\ker q\). Apply
rank–nullity to postcomposition, using its surjectivity. \(\square\)

**Corollary.** Let $q:V\to W$ be an equivariant linear map, with $V$
smooth locally finite and $U$ smooth finite dimensional. Then
$\operatorname{Hom}_K(U,\operatorname{im}q)$ is canonically isomorphic
to the range of postcomposition by $q$ in $\operatorname{Hom}_K(U,W)$.

**Proof.** Postcomposition with the inclusion $\operatorname{im}q\hookrightarrow W$
is injective. Its image is the range of postcomposition by $q$, by
the theorem applied to the surjection $V\to\operatorname{im}q$.
$\square$
