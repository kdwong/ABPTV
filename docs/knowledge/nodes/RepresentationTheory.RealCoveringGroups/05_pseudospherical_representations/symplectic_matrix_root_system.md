---
id: unitary_shimura.symplectic_matrix_root_system
title: Roots of the diagonal symplectic Cartan
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
- AlgebraicGroups.RootData
uses:
- unitary_shimura.symplectic_matrix_cartan
- root_data.recognize_type_c_root_set
- unitary_shimura.type_c_double_edge_rotations
- unitary_shimura.classical_compact_single_edge_matrix
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootSystem
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCBaseAdjacency
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedRankTwo
  declarations:
  - Langlands.RealCoveringGroups.exists_rootSetC_of_symplecticLieEquiv
  - Langlands.RealCoveringGroups.exists_hasCartanType_C_of_symplecticLieEquiv
  - Langlands.RealCoveringGroups.exists_based_typeC_coordinates_of_symplecticLieEquiv
  - Langlands.RealCoveringGroups.typeC_adjacent_indices_consecutive
  - Langlands.RealCoveringGroups.exists_typeC_base_prescribed_quarter_exclusion_of_matrix_exponential
verification:
  alignment: pending
---

# Roots of the diagonal symplectic Cartan

**Proposition.** Let $`\mathfrak g`$ be a finite-dimensional real Lie
algebra with nondegenerate Killing form, and let $`\mathfrak a`$ be a
split Cartan subalgebra. Suppose $`d:\mathfrak g\to \mathfrak{sp}(2r,\mathbb R)`$ is a Lie algebra isomorphism carrying
$`\mathfrak a`$ onto the diagonal symplectic Lie subalgebra.
Let $`e_i\in\mathfrak a^*`$ be the $`i`$-th coordinate functional in
the first diagonal block of $`dH`$, for $`H\in\mathfrak a`$.
Then the $`e_i`$ form a basis of $`\mathfrak a^*`$, and the root set
is $`\lbrace\pm 2e_i\rbrace\cup\lbrace\pm e_i\pm e_j\mid i\ne j\rbrace`$. It admits a
base with the standard Cartan matrix of type $`C_r`$. In the standard
ordering the simple roots are $`e_1-e_2,\ldots,e_{r-1}-e_r,2e_r`$.

**Proof.** The second diagonal block is the negative of the first,
so the first block identifies $`\mathfrak a`$ with $`\mathbb R^r`$.
The diagonal positions therefore have distinct coordinate
functionals $`e_i`$ and $`-e_i`$. For a nonzero root vector, choose a
nonzero entry of its image under $`d`$. The commutator with a diagonal
matrix shows that the root is the difference of the functionals at
the row and column positions. The positions are distinct since the
root is nonzero.

Conversely, at any distinct positions $`p,q`$ the standard symplectic
root matrix has entry one at $`(p,q)`$ and is a simultaneous
eigenvector for the diagonal adjoint action with weight equal to
that difference. Its inverse image under $`d`$ is a nonzero root
vector. The differences between distinct signed coordinates are
exactly the asserted root set. The ordered base and its Cartan matrix follow from
[[node:root_data.recognize_type_c_root_set|type C recognition]].
$`\square`$

**Corollary.** In the ordered simple base, adjacent roots have
consecutive indices. Under the diagonal Cartan, exponential comparison,
and smoothness hypotheses for the prescribed type $`C`$ rotations, no
adjacent pair of projected quarter rotations has a common nonzero
negative eigenvector in a smooth finite-dimensional representation of
level at most two along the projected family.

**Proof.** Adjacent roots are linearly independent and their
Cartan pairing is nonzero. The off-diagonal entries of the type $`C_r`$
Cartan matrix vanish except at consecutive indices. If neither root is
the final root, apply the single-edge exclusion to the two successive
differences. At the final edge, the two functionals are $`e_{r-1}-e_r`$
and $`2e_r`$. Apply the double-edge exclusion with the short difference
written in the opposite order, which reverses the corresponding
matrix generator. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCPrescribedRankTwo.lean#L334) includes supplementary proofs for this entry.
