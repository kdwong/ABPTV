---
id: unitary_shimura.exterior_tensor_sign_invariants
title: Diagonal sign invariants in an exterior tensor square
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSignInvariants
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactExteriorDegrees
  declarations:
    - Langlands.RealCoveringGroups.specialOrthogonal_commute_positive_diagonal_iff
    - Langlands.RealCoveringGroups.orthogonal_normalizes_positive_diagonal_iff
    - Langlands.RealCoveringGroups.exists_specialOrthogonal_signedPermutation
    - Langlands.RealCoveringGroups.card_eq_two_mul_of_exteriorTensor_complement
    - Langlands.RealCoveringGroups.exteriorTensor_fixed_diagonal_signs_iff_of_degrees
    - Langlands.RealCoveringGroups.exteriorTensor_degrees_eq_of_nonzero_diagonal_sign_fixed
    - Langlands.RealCoveringGroups.typeAExteriorDegrees_eq_of_fixed_intertwiner
    - Langlands.RealCoveringGroups.exteriorTensor_fixed_compact_centralizer_iff
    - Langlands.RealCoveringGroups.exteriorPower_signedPermutation_basis
    - Langlands.RealCoveringGroups.exteriorTensor_signedPermutation_diagonal
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Diagonal sign invariants in an exterior tensor square

Let $`I`$ be a nonempty finite ordered set, let $`E=\mathbb C^I`$ with coordinate
basis $`(e_i)_{i\in I}`$, and let $`A`$ be the group of positive real diagonal
matrices of determinant one on $`\mathbb R^I`$. Put
$`M=Z_{\mathrm{SO}(\mathbb R^I)}(A)`$. For $`S\subseteq I`$ of cardinality
$`k`$, let $`e_S`$ be the exterior product of its coordinate vectors in
increasing order.

**Proposition.** The group $`M`$ consists of the determinant-one diagonal
sign matrices. The orthogonal normalizer of $`A`$ consists of the signed
permutation matrices, and every permutation has a representative of
determinant one. A tensor in $`\bigwedge^k E\otimes\bigwedge^k E`$ is
$`M`$-fixed if and only if each of its nonzero coordinates in the basis
$`e_S\otimes e_T`$ has $`T=S`$ or $`T=S^c`$. The latter equality requires
$`|I|=2k`$. Each signed permutation with underlying permutation $`\sigma`$
sends $`e_S\otimes e_S`$ to $`e_{\sigma S}\otimes e_{\sigma S}`$.

**Proof.** Given distinct $`i,j\in I`$, there is an element of $`A`$ with
diagonal entries $`2`$ at $`i`$, $`1/2`$ at $`j`$, and $`1`$ elsewhere. A commuting
matrix therefore has zero off-diagonal entries. For a diagonal orthogonal
matrix, every diagonal entry squares to one, and the determinant is
their product.

If an orthogonal matrix normalizes $`A`$, each column is a common
eigenvector for $`A`$. The separating elements just constructed show that
each such column has at most one nonzero entry. The columns form an
orthonormal basis, so those entries lie in distinct rows and are signs.
Conversely, signed permutations normalize $`A`$ by permuting diagonal
entries. A permutation matrix can be multiplied by a diagonal matrix
whose first entry is its determinant and whose other entries are one,
giving a representative of determinant one.

The action of a diagonal sign matrix on $`e_S\otimes e_T`$ is multiplication
by the product of its signs over the symmetric difference of $`S`$ and $`T`$.
For a nonempty proper symmetric difference, choosing one negative sign
inside it and one outside it gives determinant one and eigenvalue minus
one. The empty and full symmetric differences give eigenvalue one for
every determinant-one sign matrix. Thus the only indices of nonzero
coordinates of fixed tensors satisfy $`T=S`$ or $`T=S^c`$. Complementary sets
of equal cardinality each have cardinality $`|I|/2`$.

A signed permutation sends $`e_S`$ to a sign times $`e_{\sigma S}`$, since
both the coordinate signs and the sign of reordering the exterior product
are signs. Squaring the factor gives the asserted action on the diagonal
tensors. $`\square`$

**Proposition.** Let $`r,s`$ be nonnegative integers. A tensor in
$`\bigwedge^r E\otimes\bigwedge^s E`$ is fixed by all determinant-one
diagonal sign matrices if and only if every nonzero coordinate in the
basis $`e_S\otimes e_T`$ satisfies $`T=S`$ or $`T=S^c`$. If $`2r,2s\leq |I|`$
and the fixed tensor is nonzero, then $`r=s`$.

**Proof.** The eigencharacter on $`e_S\otimes e_T`$ is the product of the
signs on the symmetric difference of $`S`$ and $`T`$. The two-sign test in
the preceding proof gives precisely the empty and full symmetric
differences in every pair of exterior degrees. A nonzero fixed tensor
has at least one nonzero coordinate. For equal subsets the degrees
coincide. For complementary subsets the degrees sum to $`|I|`$, so the
two half-dimension bounds force both to equal $`|I|/2`$. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/exterior_tensor_sign_invariants.md) includes supplementary proofs for this entry.
