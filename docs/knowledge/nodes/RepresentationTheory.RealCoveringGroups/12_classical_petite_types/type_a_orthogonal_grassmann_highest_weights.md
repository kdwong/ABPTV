---
id: unitary_shimura.type_a_orthogonal_grassmann_highest_weights
title: Necessary highest-weight conditions for the real orthogonal Grassmannian
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_isotropic_root_spaces
- unitary_shimura.type_a_orthogonal_block_borel
- unitary_shimura.type_a_orthogonal_block_exponential
- unitary_shimura.type_a_orthogonal_block_rotation_weights
- unitary_shimura.periodic_simultaneous_weights
- unitary_shimura.compact_coinduction_exactness
- unitary_shimura.orthogonal_exterior_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannHighestWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
  declarations:
  - Langlands.RealCoveringGroups.exists_typeABlockInvariant_pairedHighestWeight
verification:
  alignment: pending
---

# Necessary highest-weight conditions for the real orthogonal Grassmannian

Fix paired isotropic coordinates for $`\mathrm{SO}(n)`$ and an
injective real height function that is negated by the opposite map.
Index the positive coordinates in strictly decreasing order of height.
For each positive coordinate the diagonal paired matrix unit is the
image of the imaginary tangent of the corresponding real plane
rotation. Assume that the image of the block Lie algebra, under this
same isotropic comparison, spans the complex orthogonal Lie algebra
together with the Borel associated with the height function.

**Proposition.** Let $`V`$ be a smooth irreducible finite-dimensional
complex representation of $`\mathrm{SO}(n)`$ and let $`l`$ be a
nonzero linear functional invariant under its coordinate-block
subgroup. There is a highest-weight vector $`v`$ with $`l(v)\ne0`$.
In the paired coordinates its weights $`m_i`$ are even integers, with
$`m_i=0`$ when the two real coordinates of the plane lie in the same
block. They satisfy $`m_i\ge |m_j|`$ for $`i<j`$, and are nonnegative
in the presence of an unpaired coordinate.

**Proof.** The diagonal directions of the paired Lie algebra commute,
so their actions, and hence the real rotation differentials, commute.
Periodicity gives a simultaneous integral weight decomposition for
the imaginary differentials. Choose a joint eigenvector whose
eigenvalue under the height diagonal is maximal in real part.
Positive adjoint eigenvectors annihilate it by maximality. Evaluation
at this highest-weight vector is injective on block-invariant linear
functionals, so its value under $`l`$ is nonzero. The half-turn and
same-block rotation comparisons imply evenness and the asserted
vanishing. The paired root $`\mathfrak{sl}_2`$ relations give the
stated dominance inequalities. $`\square`$

**Corollary.** In dimension $`2r`$ or $`2r+1`$, fix $`0\le q\le r`$ and let
$`A`$ be the set of the first real coordinates of the first $`q`$
planes. If an irreducible smooth special orthogonal type occurs in
the functions on the Grassmannian of $`q`$-planes, then its highest
weight has even coordinates and vanishes after the $`q`$th plane.
Its coordinates satisfy the usual dominance inequalities for the
paired coordinates, with either sign permitted in the final
coordinate in even dimension.

**Proof.** Choose the positive heights $`r-i`$ for indices $`0\le i<r`$.
The threshold $`r-q`$ selects exactly the first $`q`$ planes.
The paired block and Borel comparison in even or odd dimension
provides the compatible isotropic realization. Evaluation of the
Grassmannian intertwiner at the identity gives a nonzero invariant
functional by Frobenius reciprocity. Apply the proposition. Each
plane after the first $`q`$ lies wholly in the complement of $`A`$.
$`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/type_a_orthogonal_grassmann_highest_weights.md) includes supplementary proofs for this entry.
