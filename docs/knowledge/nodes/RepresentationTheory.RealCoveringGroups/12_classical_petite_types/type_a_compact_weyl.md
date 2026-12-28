---
id: unitary_shimura.type_a_compact_weyl
title: The compact Weyl quotient in type A
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.exterior_tensor_sign_invariants
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeyl
  declarations:
  - Langlands.RealCoveringGroups.specialLinearDiagonalCartan
  - Langlands.RealCoveringGroups.specialOrthogonalToSpecialLinear
  - Langlands.RealCoveringGroups.specialLinearOrthogonalSubgroup
  - Langlands.RealCoveringGroups.specialOrthogonalEquivSpecialLinearOrthogonalSubgroup
  - Langlands.RealCoveringGroups.mem_typeACompactNormalizer_iff
  - Langlands.RealCoveringGroups.typeACompactNormalizerPermutation
  - Langlands.RealCoveringGroups.typeACompactNormalizerPermutation_entries
  - Langlands.RealCoveringGroups.typeACompactNormalizerPermutation_ker
  - Langlands.RealCoveringGroups.typeACompactNormalizerPermutation_surjective
  - Langlands.RealCoveringGroups.typeACompactWeylEquiv
  - Langlands.RealCoveringGroups.typeACompactNormalizerToOrthogonal
verification:
  alignment: pending
---

# The compact Weyl quotient in type A

Let $`n\geq 1`$, let $`G=\mathrm{SL}(n,\mathbb R)`$, and let $`A`$
be the subgroup of determinant-one diagonal matrices. Let $`K`$ be the
image of $`\mathrm{SO}(n)`$ under its inclusion in $`G`$. Put
$`N=K\cap N_G(A)`$ and $`M=K\cap A`$.

**Proposition.** The homomorphism $`N\to S_n`$ assigning to a matrix
the permutation of the row indices of its nonzero column entries is
surjective with kernel $`M`$. Thus $`N/M\simeq S_n`$.

**Proof.** If $`g\in N`$ and $`a`$ is a positive diagonal matrix of
determinant one, then $`b=g^{-1}ag`$ is diagonal. Fix a column $`j`$
and choose $`i`$ with $`g_{ij}\ne 0`$. The equality $`ag=gb`$ gives
$`b_{jj}=a_{ii}>0`$. Thus $`g`$ normalizes the positive diagonal torus
and is a signed permutation matrix. Conversely, every determinant-one
signed permutation matrix conjugates a diagonal matrix by permuting
its diagonal entries and therefore belongs to $`N`$.

Each column has a unique nonzero entry. Matrix multiplication composes
the corresponding permutations, and the kernel consists of the
diagonal matrices in $`N`$. Every permutation is represented by a
determinant-one signed permutation matrix. The first isomorphism
theorem gives the assertion. $`\square`$
