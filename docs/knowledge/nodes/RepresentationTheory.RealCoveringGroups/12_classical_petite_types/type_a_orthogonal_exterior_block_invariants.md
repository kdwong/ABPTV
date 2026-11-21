---
id: unitary_shimura.type_a_orthogonal_exterior_block_invariants
title: Vanishing of smaller block invariants in an orthogonal exterior orbit
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_block_subgroup
- unitary_shimura.type_a_orthogonal_exterior_restriction
- unitary_shimura.exterior_tensor_orbit_weyl
- unitary_shimura.two_row_polytabloids
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalExteriorBlockInvariants
  declarations:
  - Langlands.RealCoveringGroups.eq_zero_of_typeAOrthogonalExteriorOrbit_blockFixed
verification:
  alignment: pending
---

# Vanishing of smaller block invariants in an orthogonal exterior orbit

Let $C$ be the span of the orthogonal orbit of the square of an
exterior product of $k$ pairwise disjoint isotropic coordinate pairs.
Let $K_A$ be the orthogonal subgroup preserving the two blocks
associated to a coordinate subset $A$.

**Proposition.** If $|A|<k$ and $2k\leq n$, then $C^{K_A}=0$.

**Proof.** Let $x\in C^{K_A}$. Since $K_A$ contains all diagonal
sign matrices, the tensor $x$ has only diagonal coefficients.
The diagonal coefficient vector lies in the degree-$k$ deletion
kernel. The normalizer action on these coefficients is the
ordinary subset permutation action. In particular the coefficient
vector is fixed by the permutations preserving $A$. Since this
group contains every transposition of two coordinates outside $A$,
the [[node:unitary_shimura.two_row_polytabloids|vanishing in the deletion kernel]]
gives zero coefficients. Hence $x=0$. $\square$
