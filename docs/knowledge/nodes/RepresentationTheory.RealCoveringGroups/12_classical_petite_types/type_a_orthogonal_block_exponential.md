---
id: unitary_shimura.type_a_orthogonal_block_exponential
title: Exponential lines and differentiation for the orthogonal block subgroup
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_block_subgroup
- unitary_shimura.special_orthogonal_cayley_chart
- unitary_shimura.special_orthogonal_connected
- unitary_shimura.lie_group_exponential
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.type_a_compact_lie_algebra
- unitary_shimura.type_a_orthogonal_block_borel
- unitary_shimura.highest_weight_lowering
- unitary_shimura.orthogonal_isotropic_root_spaces
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockExponential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannHighestWeights
  declarations:
  - Langlands.RealCoveringGroups.commute_typeABlockDiagonal_iff
  - Langlands.RealCoveringGroups.typeASpecialOrthogonal_lieGroupExp_mem_block
  - Langlands.RealCoveringGroups.typeABlockInvariantLinearMap_annihilates_real_differential
  - Langlands.RealCoveringGroups.exists_typeABlockInvariantLinearMap_annihilates_complex_differential
  - Langlands.RealCoveringGroups.exists_typeABlockInvariantLinearMap_eq_of_highestVector
verification:
  alignment: pending
---

# Exponential lines and differentiation for the orthogonal block subgroup

Let $`A`$ be a subset of the coordinate indices. The block involution
$`S_A`$ is diagonal, with entry $`1`$ on $`A`$ and $`-1`$ elsewhere. Write
$`K_A`$ for the subgroup of the real orthogonal group preserving the
coordinate span of $`A`$ and its orthogonal complement.

**Lemma.** Over a field of characteristic zero, the matrices
commuting with $`S_A`$ are precisely the matrices whose entries across
the two blocks are zero.

**Proof.** The $`(i,j)`$ commutation equation is
$`X_{ij}(S_A)_{jj}=(S_A)_{ii}X_{ij}`$. The two signs agree on the
same block and differ by two in absolute value across blocks.
$`\square`$

**Proposition.** If the real skew matrix $`X`$ has zero entries
across the two blocks, then the exponential line of $`X`$ in Cayley
tangent coordinates lies in $`K_A`$.

**Proof.** The smooth inclusion of the special orthogonal group in
the matrix units carries its exponential line to a matrix
exponential line. The tangent in matrix coordinates is $`2X`$ by the
Cayley derivative. The matrix $`2X`$ commutes with $`S_A`$, so every
matrix in its exponential line commutes with $`S_A`$. The lemma
identifies this condition with membership in $`K_A`$. $`\square`$

**Corollary.** For a smooth finite-dimensional representation of the
real special orthogonal group, a linear functional invariant under
the intersection with $`K_A`$ annihilates the differentiated action
of every real skew matrix with zero entries across the blocks. Under
the matrix complexification it annihilates the action of every
complex skew matrix commuting with $`S_A`$.

**Proof.** Evaluate the orbit of an arbitrary vector under the
exponential line in the proposition. The resulting scalar function
is constant by invariance. Its derivative at zero is the functional
evaluated on the differentiated action. For the complex assertion,
the real and imaginary skew matrices in the entrywise decomposition
both have zero entries across the blocks. Complex linearity gives
the asserted vanishing. $`\square`$

**Corollary.** Let $`V`$ be a smooth finite-dimensional irreducible
representation of the standard real special orthogonal group. Fix an
isotropic Lie equivalence that carries the centralizer of $`S_A`$ to a
subalgebra spanning the paired orthogonal Lie algebra together with
the Borel. A functional on $`V`$ invariant under the special orthogonal
intersection with $`K_A`$ is determined by its value on a nonzero
highest-weight vector for this Borel.

**Proof.** Connectedness identifies irreducibility of $`V`$ with
irreducibility under the complexified differential. The preceding
corollary gives annihilation of the block Lie algebra. Apply the
[[node:unitary_shimura.highest_weight_lowering|complementary generation theorem]]
to the block algebra and the Borel. $`\square`$
