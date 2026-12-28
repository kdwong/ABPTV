---
id: unitary_shimura.smooth_locally_finite_intertwiner_lifting
title: Exactness of compact multiplicity spaces
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_orbit_fixed_point
- unitary_shimura.finite_smooth_subrepresentation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteCompactIntertwinerLifting
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SemisimpleMultiplicity
  declarations:
  - Langlands.RealCoveringGroups.exists_intertwining_lift_of_smoothFinite
  - Langlands.RealCoveringGroups.isSemisimpleRepresentation_of_smoothFinite
  - Langlands.RealCoveringGroups.exists_intertwining_lift_of_semisimple
verification:
  alignment: pending
---

# Exactness of compact multiplicity spaces

**Lemma.** Let \(K\) be a compact Hausdorff Lie group. Let \(U,S,T\)
be finite-dimensional complex representations, with the actions on
\(U\) and \(S\) smooth. Suppose that \(q:S\to T\) and \(f:U\to T\)
are equivariant and that \(f\) has a linear lift through \(q\).
Then \(f\) has an equivariant lift through \(q\).

**Proof.** Denote the representations on $U,S,T$ by $\tau,\rho,\sigma$.
For a linear lift $\ell:U\to S$ satisfying $q\ell=f$, consider its
orbit for the action $k\cdot\ell=\rho(k)\ell\tau(k^{-1})$ on the real
vector space underlying $\operatorname{Hom}_{\mathbb C}(U,S)$.
The matrix entries are continuous, so the orbit maps are continuous.
For each $k\in K$,
$$
q(k\cdot\ell)=\sigma(k)f\tau(k^{-1})=f.
$$
The equation $qa=f$ defines a closed affine subspace. It contains
the orbit and hence its closed convex hull. By the
[[node:unitary_shimura.compact_orbit_fixed_point|fixed point lemma]]
there is a lift $a$ in this hull satisfying $\rho(k)a=a\tau(k)$
for every $k\in K$. $\square$

**Corollary.** Every smooth finite-dimensional complex representation
of a compact Hausdorff Lie group is semisimple.

**Proof.** For an invariant subspace $S$ of $V$, the quotient action
on $V/S$ is smooth since each orbit map is obtained by applying the
quotient map to an orbit map in $V$. Apply the lemma to a linear
section of $V\to V/S$ and the identity on $V/S$. The image of the
resulting equivariant section is an invariant complement of $S$.
$\square$

**Theorem.** Let \(K\) be a monoid and \(U,V,W\) linear representations
over a field. If \(V\) is semisimple and \(q:V\to W\) is a surjective
intertwiner, then postcomposition by \(q\) maps
\(\operatorname{Hom}_K(U,V)\) onto \(\operatorname{Hom}_K(U,W)\).

**Proof.** Choose a \(K\)-stable complement \(S\) to \(\ker q\) in \(V\).
The restriction \(q|_S:S\to W\) is an equivariant isomorphism. For each
\(f\in\operatorname{Hom}_K(U,W)\) the composite of \((q|_S)^{-1}f\)
with the inclusion \(S\hookrightarrow V\) is the required lift. \(\square\)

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
semisimple and $U$ any representation of $K$ over the same field. Then
$\operatorname{Hom}_K(U,\operatorname{im}q)$ is canonically isomorphic
to the range of postcomposition by $q$ in $\operatorname{Hom}_K(U,W)$.

**Proof.** Postcomposition with the inclusion $\operatorname{im}q\hookrightarrow W$
is injective. Its image is the range of postcomposition by $q$, by
the theorem applied to the surjection $V\to\operatorname{im}q$.
$\square$

The earlier Lean edition contains supporting arguments in [`CompactMultiplicityExactness.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactMultiplicityExactness.lean).
