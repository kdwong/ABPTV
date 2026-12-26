---
id: classical_and_exceptional_groups.type_b_matrix_killing
title: Killing form and Lie algebra comparison in type B
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.type_b_matrix_involution
- classical_and_exceptional_groups.type_b_matrix_root_system
- root_data.split_cartan_lie_basis
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixKilling
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.center_typeB_eq_bot
  - Langlands.ClassicalAndExceptionalGroups.isKilling_typeB
  - Langlands.ClassicalAndExceptionalGroups.exists_lieEquiv_typeB_map_cartan_of_hasCartanType
verification:
  alignment: pending
---

# Killing form and Lie algebra comparison in type B

**Proposition.** The Lie algebra of the split odd orthogonal group
has zero center and nondegenerate Killing form.

**Proof.** Let $`X`$ be central. Since $`X`$ normalizes the diagonal
Cartan subalgebra, self-normalization implies that $`X`$ is diagonal.
The diagonal entries on each hyperbolic pair are $`h_i,-h_i`$, and
the entry on the remaining line is zero. The bracket with the
standard root matrix at position $`(i^+,0)`$ has entry $`h_i`$ at that
position. Centrality implies $`h_i=0`$ for every $`i`$, hence $`X=0`$.

In the faithful matrix representation obtained by rescaling the
coordinates, the Cartan involution acts by negative transpose.
Positivity of the twisted Killing form on the derived algebra
implies that the solvable radical is central. The radical is
therefore zero, and Cartan's criterion gives the claimed
nondegeneracy. $`\square`$

**Corollary.** Let $`r\geq 1`$ and let $`\mathfrak g`$ be a
finite-dimensional simple real Lie algebra with a splitting Cartan
whose root system admits a base of type $`B_r`$. Then
$`\mathfrak g\simeq\mathfrak{so}(r+1,r)`$ by an isomorphism carrying
the specified splitting Cartan onto the diagonal Cartan.

**Proof.** The diagonal splitting Cartan of the standard split odd
orthogonal algebra has a base of type $`B_r`$. Apply the Lie algebra
comparison for matching Cartan matrices and the proposition.
$`\square`$
