---
id: unitary_shimura.classical_compact_single_edge_matrix
title: Compact matrix brackets for three coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.linear_petite_rank_two
- unitary_shimura.type_a_compact_plane_rotation
- unitary_shimura.symplectic_compact_cartan
- unitary_shimura.type_c_double_edge_rotations
- unitary_shimura.type_c_prescribed_root_rotations
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalCompactSingleEdgeMatrix
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactRankTwo
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedRankTwo
  declarations:
  - Langlands.RealCoveringGroups.compactSingleEdge_skewMatrix_brackets
  - Langlands.RealCoveringGroups.eq_zero_of_typeA_compactSingleEdge_quarterRotations_neg
  - Langlands.RealCoveringGroups.typeC_compactSingleEdge_matrix_brackets
  - Langlands.RealCoveringGroups.eq_zero_of_typeC_compactSingleEdge_exp_quarterRotations_neg
  - Langlands.RealCoveringGroups.eq_zero_of_typeC_prescribedSingleEdge_quarterRotations_neg_of_matrix_exponential
verification:
  alignment: pending
---

# Compact matrix brackets for three coordinates

**Proposition.** For distinct coordinate indices $`i,j,k`$, write $`E_{ab}`$ for the matrix with a single nonzero entry $`1`$ at $`(a,b)`$. Set $`X=E_{ij}-E_{ji}`$ and $`Y=E_{jk}-E_{kj}`$. Then $`[X,[X,Y]]=-Y`$ and $`[Y,[X,Y]]=X`$. The same identities hold for the compact symplectic generators of $`e_i-e_j`$ and $`e_j-e_k`$.

**Proof.** The matrix unit multiplication rule gives $`[X,Y]=E_{ik}-E_{ki}`$. Applying the same identity to the ordered triples $`(j,i,k)`$ and $`(j,k,i)`$ gives the two double brackets. The map $`U\mapsto\mathrm{diag}(U,U)`$ preserves commutators and sends the two skew matrices to the two compact symplectic generators. $`\square`$

**Corollary.** Suppose the matrix entries of the compact subgroup of the diagonal special linear group are smooth. For smooth standard plane rotations on the pairs $`(i,j)`$ and $`(j,k)`$, a smooth compact representation of level at most two along both curves has no nonzero vector on which both quarter rotations act by $`-1`$.

**Proof.** The rotation block has derivative $`X`$ or $`Y`$ at zero, respectively. The smooth faithful matrix inclusion has injective Lie differential, so the proposition gives the double-bracket identities in the compact Lie algebra. Both plane rotations have period $`2\pi`$. The compact $`A_2`$ sign exclusion now applies. $`\square`$

**Theorem.** Suppose the real entries of the compact symplectic matrix subgroup are smooth. Let $`\alpha`$ and $`\beta`$ be smooth one-parameter subgroups given by the standard matrix exponentials for $`e_i-e_j`$ and $`e_j-e_k`$, in either orientation of each parameter. In any smooth finite-dimensional complex representation in which both imaginary differentials have eigenvalues of absolute value at most two, the quarter rotations of $`\alpha`$ and $`\beta`$ have no common nonzero negative eigenvector.

**Proof.** Independent sign changes of the two matrix generators preserve the double-bracket identities. Differentiation of the two exponentials identifies the compact tangent vectors with the signed matrix generators under the injective matrix Lie differential. The double-bracket identities therefore hold for the compact tangent vectors. Each rotation has period $`2\pi`$ by the plane rotation formula, so the compact single-edge exclusion applies. $`\square`$

**Corollary.** Under the diagonal Cartan, exponential comparison, and smoothness hypotheses of the prescribed type $`C`$ rotations, the projected quarter rotations for prescribed roots with coordinate functionals $`e_i-e_j`$ and $`e_j-e_k`$ have no common nonzero negative eigenvector in any smooth finite-dimensional complex representation of level at most two along the projected family.

**Proof.** The comparison at specified root positions gives the required matrix exponentials, and the level bound along the family gives the two spectral bounds. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCPrescribedRankTwo.lean#L205) includes supplementary proofs for this entry.
