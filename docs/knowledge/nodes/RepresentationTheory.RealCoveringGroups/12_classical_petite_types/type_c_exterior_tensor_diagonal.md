---
id: unitary_shimura.type_c_exterior_tensor_diagonal
title: Diagonal exterior tensors and the signed subset action
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.exterior_tensor_sign_invariants
- unitary_shimura.signed_subset_representations
- unitary_shimura.two_row_polytabloids
- unitary_shimura.symplectic_orthogonal_complex_action
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSignInvariants
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCExteriorTensorDiagonal
  declarations:
  - Langlands.RealCoveringGroups.exteriorTensor_fixed_all_diagonal_signs_iff
  - Langlands.RealCoveringGroups.exteriorPower_monomial_basis_commonSign
  - Langlands.RealCoveringGroups.exteriorPower_monomial_basis
  - Langlands.RealCoveringGroups.exteriorTensorDiagonal_intertwines_signedSubset
  - Langlands.RealCoveringGroups.exteriorTensorDiagonalSubspace
  - Langlands.RealCoveringGroups.mem_exteriorTensorDiagonalSubspace_iff_fixed
  - Langlands.RealCoveringGroups.exteriorTensorDiagonalFixedEquiv
  - Langlands.RealCoveringGroups.symplecticCompactExteriorTensor_fixed_diagonal_iff
verification:
  alignment: pending
---

# Diagonal exterior tensors and the signed subset action

Let $`e_S`$ denote the wedge of the coordinate vectors indexed by a subset
$`S`$ of cardinality $`k`$, in the increasing order of the coordinate indices.

**Proposition.** The vectors fixed by the independent coordinate signs
in $`(\bigwedge^k\mathbb C^n)^{\otimes 2}`$ are precisely the linear
combinations of $`e_S\otimes e_S`$. Suppose a monomial map sends
$`e_i`$ to $`d_i e_{p(i)}`$ and $`d_i^2=\varepsilon_{p(i)}\in\lbrace1,-1\rbrace`$.
The diagonal coefficient map intertwines its exterior tensor action
with the signed subset action for $`(\varepsilon,p)`$.

**Proof.** On $`e_S\otimes e_T`$ a sign change at coordinate $`i`$ acts
by $`-1`$ precisely when $`i`$ belongs to exactly one of $`S`$ and $`T`$.
Thus an invariant tensor has zero coefficients off the diagonal,
and its diagonal coefficients can be prescribed independently.
On $`e_S`$, the monomial map acts by the product of the $`d_i`$ for
$`i\in S`$, multiplied by the sign of the permutation ordering the
image subset. On $`e_S\otimes e_S`$ this sign squares to one and the
remaining coefficient is $`\prod_{j\in p(S)}\varepsilon_j`$. The map
sends tensors with unequal indices to tensors with unequal indices,
so the same intertwining identity holds on the whole tensor space.
$`\square`$


**Corollary.** The fixed subspace of the diagonal compact Cartan on
the exterior tensor square of the defining complex symplectic compact
action is precisely the diagonal tensor subspace.

**Proof.** The complex coordinate matrices of that Cartan run through
all independent diagonal signs. Apply the fixed-space criterion.
$`\square`$

The sign of the exterior reordering depends only on the subset and the permutation. Hence two monomial actions with the same permutation have the same exterior reordering sign, independently of their column scalars.
