---
id: unitary_shimura.type_a_spherical_interblock_intertwiners
title: Interblock intertwiners of the original scalar principal series
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_parabolic_coordinate_interchanges
- unitary_shimura.type_a_spherical_adjacent_intertwiner
- unitary_shimura.type_a_compact_rank_one_bijection
- unitary_shimura.type_a_triangular_orthogonal_factors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalInterblockIntertwiners
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalInterblockIsomorphism
  declarations:
  - Langlands.RealCoveringGroups.exists_typeASphericalInterblockIntertwiner
  - Langlands.RealCoveringGroups.exists_typeASphericalInterblockIsomorphism
verification:
  alignment: pending
---

# Interblock intertwiners of the original scalar principal series

**Proposition.** Suppose a finite sequence of
[[node:unitary_shimura.type_a_parabolic_coordinate_interchanges|admissible interchanges]]
sends a list $u$ of $n$ labels to a list $v$. Let $I_u$ and $I_v$ be the
actual normalized scalar principal series of $\mathrm{GL}(n,\mathbb R)$
whose inducing parameters are the respective lists of real coordinates.
For every finite-dimensional smooth orthogonal representation with
rotation weights of absolute value at most two in each coordinate plane,
there is a homomorphism $I_u\to I_v$ which carries the normalized
spherical vector to the normalized spherical vector and induces an
isomorphism on the multiplicity space of that representation.

**Proof.** An admissible step is an adjacent transposition with
nonnegative coroot value different from one. If the value is positive,
divide the simple-root integral by its nonzero scalar on the normalized
spherical vector. Its induced map on the specified multiplicity space
is an isomorphism. If the coroot value is zero, the two exchanged
coordinates agree and the identity has the required properties.
Compose along the sequence. $\square$

**Corollary.** Suppose also that $\lambda_x-\lambda_y$ is outside the
positive odd integers whenever $x$ and $y$ are labels of the original
list in blocks one and zero, respectively. Then the normalized
interblock map is an isomorphism of the original principal series.

**Proof.** The labels at every stage are a permutation of the
original labels. Each positive coroot value is the parameter
difference of the two exchanged labels, so the all-types rank-one
bijection applies. An interchange of two equal coordinates acts
by the identity. Thus every normalized factor is bijective, and so
is their composite. $\square$
