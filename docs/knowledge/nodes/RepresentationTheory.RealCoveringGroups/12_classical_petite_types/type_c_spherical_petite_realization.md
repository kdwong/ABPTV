---
id: unitary_shimura.type_c_spherical_petite_realization
title: Realization of signed subset classes by type C compact types
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_c_exterior_tensor_weyl
- unitary_shimura.exterior_tensor_rotation_level
- unitary_shimura.exterior_tensor_smooth
- unitary_shimura.spherical_petite_realization
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactRootWeights
  declarations:
  - Langlands.RealCoveringGroups.signedSubsetWeylType_mem_typeCSphericalPetiteWeylConstituents
  - Langlands.RealCoveringGroups.typeCCoordinateRotation_weights
verification:
  alignment: pending
---

# Realization of signed subset classes by type C compact types

**Proposition.** Let $`K`$ be the orthogonal compact subgroup of the
standard real symplectic matrix group and $`A`$ its split diagonal
Cartan. Assume the real matrix entries on $`K`$ are smooth. Fix smooth
curves through the identity of $`K`$ and an exterior degree $`k`$ with
$`0\leq k\leq n`$. Suppose that along each curve the defining complex
representation has a common eigenbasis with characters $`e^{im_jt}`$
for integers $`m_j`$, and that the sum of the weights on any $`k`$-element
subset lies between $`-1`$ and $`1`$. Relative to the corresponding tangent
vectors, the signed subset class of degree $`k`$ belongs to the
spherical petite Weyl constituent set.

**Proof.** The entries of the defining complex matrix are smooth
linear combinations of the real matrix entries. The exterior tensor
square is therefore smooth. Its level is at most two by the exterior
weight bound. Its spherical multiplicity is the irreducible signed
subset representation of the compact Weyl quotient. The compact
summand realization theorem gives the desired petite compact type.
$`\square`$

**Corollary.** A coordinate rotation with angle $`t`$ on a single real
symplectic plane has weight $`1`$ on the corresponding complex coordinate
and weight zero on all other coordinates. Its exterior weight sums
therefore satisfy the hypothesis of the proposition.

**Proof.** The defining action has diagonal entry $`\cos t+i\sin t=e^{it}`$
on that coordinate and $`1`$ elsewhere. Each exterior basis vector
contains the coordinate at most once. $`\square`$
