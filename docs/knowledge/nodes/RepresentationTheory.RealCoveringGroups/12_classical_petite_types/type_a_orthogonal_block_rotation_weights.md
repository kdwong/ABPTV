---
id: unitary_shimura.type_a_orthogonal_block_rotation_weights
title: Plane weights of orthogonal block-invariant functionals
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_compact_plane_rotation
- unitary_shimura.type_a_orthogonal_block_subgroup
- unitary_shimura.periodic_compact_spectrum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannHighestWeights
  declarations:
  - Langlands.RealCoveringGroups.typeACompactPlaneHalfTurn_mem_block
  - Langlands.RealCoveringGroups.typeACompactPlaneRotation_mem_block_of_same_block
  - Langlands.RealCoveringGroups.typeABlockInvariant_planeWeight
verification:
  alignment: pending
---

# Plane weights of orthogonal block-invariant functionals

Let $`A`$ be a coordinate subset and let $`K_A`$ be the orthogonal
subgroup preserving its span and orthogonal complement. Write
$`\gamma(t)`$ for the standard rotation in two distinct coordinate
directions. Its half turn $`\gamma(\pi)`$ belongs to $`K_A`$. If the
two directions belong to the same block, then $`\gamma(t)\in K_A`$
for every real $`t`$.

**Proof.** The half turn is diagonal, with signs $`-1`$ in its two
plane directions and $`1`$ elsewhere. A rotation can have nonzero
off-diagonal entries only between its two plane directions.
$`\square`$

**Proposition.** Let $`V`$ be a smooth finite-dimensional complex
representation of the real special orthogonal group. Suppose that a
linear functional $`l`$ is invariant under the intersection with $`K_A`$.
If $`v`$ has imaginary rotation weight $`z`$ and $`l(v)\ne0`$, then
$`z`$ is an even integer. If the two directions of the rotation lie
in the same block, then $`z=0`$.

**Proof.** The rotation acts on $`v`$ by $`\exp(-izt)`$. At $`t=\pi`$
invariance and $`l(v)\ne0`$ give $`\exp(-i\pi z)=1`$, which implies
$`z\in2\mathbb Z`$. If the rotation lies in the block subgroup
for every parameter, then $`\exp(-izt)=1`$ for every real $`t`$.
If $`z\ne0`$, the real parameter $`t=\pi/z`$ gives $`\exp(-izt)=-1`$,
a contradiction. Hence $`z=0`$. $`\square`$
