---
id: classical_and_exceptional_groups.symplectic_scheme_real_points
title: The real points of the affine symplectic group
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.bilinear_stabilizer_scheme
- affine_group_schemes.real_points_linear_representation
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeRealPoints
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.nonempty_symplecticGroupScheme_realPoints_mulHomeomorph
verification:
  alignment: pending
---

# The real points of the affine symplectic group

**Proposition.** For every nonnegative integer $r$, the real points of
the closed affine subgroup scheme cut out by $XJX^{\mathsf T}=J$ for the
standard alternating matrix $J$ of size $2r$ are isomorphic as a
topological group to $\operatorname{Sp}(2r,\mathbb R)$ with its matrix
topology.

**Proof.** The
[[node:classical_and_exceptional_groups.bilinear_stabilizer_scheme|point comparison]]
identifies the real points with the matrices preserving $J$ in
$\operatorname{GL}_{2r}(\mathbb R)$. Every symplectic matrix is
invertible, as follows by taking determinants of its defining equation.
The comparison is the map on real points induced by the closed
immersion into $\operatorname{GL}_{2r}$. It is a topological embedding
by the
[[node:affine_group_schemes.real_points_linear_representation|real-point embedding theorem]].
The inclusion of invertible matrices into all real matrices is an
embedding because inversion is continuous on the invertible locus.
Reindexing the matrix entries to the two blocks preserves the product
topology. Hence the resulting bijection to the symplectic matrices
is a homeomorphism. $\square$
