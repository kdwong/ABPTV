---
id: harish_chandra.derived_coordinates
title: Covariance of the adjoint matrix in the derived ideal
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.derived_killing
- harish_chandra.covariant_matrix
- harish_chandra.osborne_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.DerivedCoordinates
  declarations:
  - Langlands.HarishChandra.Osborne.derived_coordinates
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Covariance of the adjoint matrix in the derived ideal

**Proposition.** Let $\mathfrak g$ be reductive and finite dimensional, and choose a basis. The unique matrix $A$ with entries in $[\mathfrak g,\mathfrak g]$ satisfying $\kappa(Y,A_{jk})=\operatorname{ad}(Y)_{jk}$ is covariant for the pair.

**Proof.** Compact invariance of the Killing form identifies the matrix transformed by $k$ with $U^{-1}AU$ for $U=\operatorname{Ad}(k)$ in the given basis. Infinitesimal invariance gives
$$
 \kappa(Y,[X,A_{jk}])=\kappa([Y,X],A_{jk})
   =[\operatorname{ad}Y,\operatorname{ad}X]_{jk}.
$$
In each case the two sides represent the same functional and belong to the derived ideal, so uniqueness gives equality. $\square$
