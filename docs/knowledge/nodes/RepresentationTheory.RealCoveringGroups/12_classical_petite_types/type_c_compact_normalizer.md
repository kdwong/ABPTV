---
id: unitary_shimura.type_c_compact_normalizer
title: The compact Weyl quotient in the standard type C matrix group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.symplectic_orthogonal_complex_action
- unitary_shimura.signed_subset_representations
- unitary_shimura.classical_signed_weyl_groups
- unitary_shimura.symplectic_matrix_cartan
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactNormalizer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticGroupCartanCentralizer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticDiagonalExponential
  declarations:
  - Langlands.RealCoveringGroups.symplecticDiagonalMatrixSubgroup
  - Langlands.RealCoveringGroups.mem_typeCCompactNormalizer_iff
  - Langlands.RealCoveringGroups.typeCCompactNormalizerSignedPermutation
  - Langlands.RealCoveringGroups.typeCCompactNormalizerSignedPermutation_entries
  - Langlands.RealCoveringGroups.typeCCompactNormalizerSignedPermutation_ker
  - Langlands.RealCoveringGroups.typeCCompactNormalizerSignedPermutation_surjective
  - Langlands.RealCoveringGroups.typeCCompactWeylEquiv
  - Langlands.RealCoveringGroups.typeCCompactWeylEquiv_mk
  - Langlands.RealCoveringGroups.typeCCompactNormalizer_diagonal_intertwines
  - Langlands.RealCoveringGroups.mem_typeCCompactNormalizer_of_diagonal_intertwines
  - Langlands.RealCoveringGroups.exists_injective_symplecticDiagonalCoordinate
  - Langlands.RealCoveringGroups.finite_typeCCompactCartanIntersection
  - Langlands.RealCoveringGroups.mem_symplecticDiagonalMatrixSubgroup_iff_commutes_diagonal_lie
  - Langlands.RealCoveringGroups.exists_compactSymplectic_mul_exp_of_mem_diagonal
  - Langlands.RealCoveringGroups.symplecticDiagonalMatrixSubgroup_le_range_of_exp_and_compact
verification:
  alignment: pending
---

# The compact Weyl quotient in the standard type C matrix group

Let $`A`$ be the diagonal subgroup of $`\mathrm{Sp}(2n,\mathbb R)`$,
let $`K`$ be its orthogonal compact subgroup, and write $`N=N_K(A)`$.

**Lemma.** The centralizer in the symplectic group of the diagonal
symplectic Lie Cartan is $`A`$.

**Proof.** The diagonal Lie Cartan contains a diagonal matrix with
pairwise distinct entries. Any matrix commuting with it is diagonal
by comparing off-diagonal entries of the two products. Every diagonal
matrix commutes with the diagonal Lie Cartan. $`\square`$

**Lemma.** Every $`g\in A`$ is a product $`k\exp Z`$, where $`k\in A\cap K`$
and $`Z`$ belongs to the diagonal symplectic Lie Cartan. Consequently,
the image of a homomorphism into the symplectic group contains $`A`$
if it contains $`K`$ and the exponentials of the diagonal Lie Cartan.

**Proof.** The symplectic equation gives the paired diagonal entries
$`a_i,a_i^{-1}`$ of $`g`$, with $`a_i\ne 0`$. Let $`k`$ have the sign of $`a_i`$
in both positions of each pair. Let $`Z`$ have the paired entries
$`\log\lvert a_i\rvert,-\log\lvert a_i\rvert`$. Then $`k`$ is orthogonal
and symplectic, $`Z`$ is diagonal and symplectic, and their product
$`k\exp Z`$ has the required diagonal entries. The last assertion
follows because the image is a subgroup. $`\square`$

**Proposition.** A matrix in $`K`$ belongs to $`N`$ if and only if each
of its columns is a real coordinate vector multiplied by a sign,
with distinct columns supported on distinct coordinate lines.
Every such matrix sends each pair of real coordinate lines for a
complex coordinate to another pair. In the resulting complex
monomial matrix, the square of each nonzero entry is a sign.
Recording the permutation and the squared phases on the target
coordinates defines a surjective homomorphism from $`N`$ to the
signed permutation group with kernel $`A\cap K`$.

**Proof.** The diagonal subgroup contains a diagonal matrix with
distinct entries, obtained by taking distinct coordinates greater
than one in the first block and their reciprocals in the second.
If $`g\in N`$, the columns of $`g`$ are eigenvectors of this diagonal
matrix, because its conjugate by $`g^{-1}`$ is diagonal. Orthogonality
gives unit columns on distinct coordinate lines. Conversely such a
matrix conjugates diagonal matrices to diagonal matrices.

A compact symplectic matrix commutes with the complex structure,
so its columns on each real coordinate pair are determined by the
first column of that pair and have support on one pair. This yields
a complex monomial matrix with phases in $`\lbrace1,-1,i,-i\rbrace`$. Squaring
the phases in target coordinates respects matrix multiplication by
the signed permutation multiplication law. The kernel has identity
permutation and phases in $`\lbrace1,-1\rbrace`$, precisely the compact diagonal
matrices. For surjectivity, simultaneously permute both real
coordinate sets and use quarter rotations on the target pairs where
the desired signs are negative. $`\square`$

**Proposition.** For $`x\in\mathbb R^n`$, let $`D(x)`$ denote the diagonal
matrix with entries $`x_1,\ldots,x_n,-x_1,\ldots,-x_n`$. For $`g\in N`$
with signed permutation $`s=(\varepsilon,p)`$, one has
$`gD(x)g^{-1}=D(sx)`$, where $`(sx)_i=\varepsilon_i x_{p^{-1}(i)}`$.
Moreover, a matrix in $`K`$ that conjugates a regular diagonal element
$`D(x)`$ to a diagonal element belongs to $`N`$, where regular means that
all diagonal entries are distinct.

**Proof.** On the real pair of coordinate lines indexed by $`j`$, the
complex matrix entry of $`g`$ is real or purely imaginary according as
its square is $`1`$ or $`-1`$. In the first case, $`g`$ preserves the order of
the two lines when carrying them to the pair indexed by $`p(j)`$. In the
second case, it interchanges them. This gives the stated formula.
Regular $`D(x)`$ exist by taking distinct positive $`x_j`$. The converse
follows from the distinct eigenspaces of a regular diagonal matrix,
which force $`g`$ to permute the real coordinate lines. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCCompactNormalizer.lean#L542) includes supplementary proofs for this entry.
