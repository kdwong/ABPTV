---
id: unitary_shimura.type_a_orthogonal_block_subgroup
title: Orthogonal subgroups of two coordinate blocks
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_positive_determinant
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockSubgroup
  declarations:
  - Langlands.RealCoveringGroups.typeAOrthogonalSigns
  - Langlands.RealCoveringGroups.typeAOrthogonalPermutation
  - Langlands.RealCoveringGroups.typeAOrthogonalPermutation_entry
  - Langlands.RealCoveringGroups.typeAOrthogonalBlockSubgroup
  - Langlands.RealCoveringGroups.mem_typeAOrthogonalBlockSubgroup_iff
  - Langlands.RealCoveringGroups.typeAOrthogonalSigns_mem_block
  - Langlands.RealCoveringGroups.typeAOrthogonalPermutation_mem_block
verification:
  alignment: pending
---

# Orthogonal subgroups of two coordinate blocks

Let $A$ be a subset of a finite coordinate set $I$. Let $s_A$ be the
diagonal matrix acting by $-1$ on the coordinates in $A$ and by $1$ on
the remaining coordinates. Denote its centralizer in the orthogonal
group by $K_A$.

**Proposition.** The group $K_A$ consists precisely of the orthogonal
matrices that have zero entries between the two coordinate blocks.
It contains every diagonal sign matrix and every permutation matrix
whose permutation preserves $A$.

**Proof.** The $(i,j)$ entry of $s_Ag-gs_A$ is
$(s_A(i,i)-s_A(j,j))g_{ij}$. The coefficient vanishes for indices in the
same block and is $2$ or $-2$ for indices in distinct blocks. This gives
the claimed description. A diagonal matrix has zero entries between
distinct blocks, and so does any permutation matrix preserving the
blocks. Both kinds of matrices are orthogonal. $\square$
