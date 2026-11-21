---
id: unitary_shimura.type_a_orthogonal_grassmann_compact_finite
title: The smooth compact-finite orthogonal Grassmannian representation
kind: definition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_cayley_lie_group
- unitary_shimura.type_a_orthogonal_grassmann_restriction
- unitary_shimura.smooth_locally_finite_semisimple
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannCompactFinite
  declarations:
  - Langlands.RealCoveringGroups.typeAOrthogonalGrassmannCompactFiniteFunctions
  - Langlands.RealCoveringGroups.mem_typeAOrthogonalGrassmannCompactFiniteFunctions_iff
  - Langlands.RealCoveringGroups.isSemisimple_typeAOrthogonalGrassmannCompactFiniteFunctions
  - Langlands.RealCoveringGroups.finite_smooth_of_typeAOrthogonalGrassmannCompactFiniteFunctions
verification:
  alignment: pending
---

# The smooth compact-finite orthogonal Grassmannian representation

**Definition.** Let $K$ be the real orthogonal matrix group and let $B$ be the subgroup preserving a fixed coordinate plane. On the right translation representation of $K$ on complex-valued functions on $B\backslash K$, let $Z(B)$ be the smooth locally finite part. The smooth structure on $K$ is the orthogonal Cayley atlas.

**Proposition.** A function on $B\backslash K$ lies in $Z(B)$ precisely when it is smooth as a function on $K$ and belongs to a finite-dimensional $K$-invariant subspace. The representation $Z(B)$ is semisimple. Every irreducible subrepresentation of $Z(B)$ is finite-dimensional and smooth.

**Proof.** The smooth coinduction comparison gives the membership criterion. By compactness of $K$, smooth local finiteness implies semisimplicity. In an irreducible subrepresentation, choose a nonzero vector. It lies in a finite-dimensional smooth invariant subspace of the irreducible subrepresentation, because smooth local finiteness is inherited by subrepresentations. This subspace is the whole irreducible representation. $\square$
