---
id: unitary_shimura.orthogonal_exterior_tensor_level
title: Level of the exterior tensor on a compact orthogonal product
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_rank_one_rotations
- unitary_shimura.orthogonal_negative_factor_level
- unitary_shimura.exterior_tensor_rotation_level
- unitary_shimura.exterior_tensor_smooth
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorTensorLevel
  declarations:
  - Langlands.RealCoveringGroups.orthogonalProductExteriorRepresentation
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_orthogonalProductExterior
  - Langlands.RealCoveringGroups.orthogonalProductExterior_pairedRotation_bound
  - Langlands.RealCoveringGroups.orthogonalProductExterior_doubledRotation_bound
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_orthogonalProductExterior
verification:
  alignment: pending
---

# Level of the exterior tensor on a compact orthogonal product

For a smooth representation $`\rho`$ and a smooth curve $`\gamma`$ through the identity, its imaginary differential along $`\gamma`$ is the endomorphism $`i\thinspace d\rho(\dot\gamma(0))`$.

**Proposition.** Let $`P`$ and $`Q`$ be finite coordinate sets. For $`j,k\geq 0`$, the external tensor product

$$
\bigwedge^j\mathbb C^P\otimes_{\mathbb C}\bigwedge^k\mathbb C^Q
$$

is a smooth representation of $`\mathrm{SO}(P)\times\mathrm{SO}(Q)`$ in the product Cayley atlas. Suppose that a curve rotates a coordinate plane of the first factor through angle $`t`$ and a coordinate plane of the second factor through angle $`dt`$, with $`d\in\lbrace-1,1\rbrace`$. Then every eigenvalue of the imaginary differential at its tangent vector has modulus at most two. The same bound holds for the curve that rotates a plane of the first factor through angle $`2t`$ and fixes the second factor.

**Proof.** Each complex coordinate matrix entry is smooth in the Cayley atlas. The matrix coefficients in exterior bases are minors, so the tensor product is smooth. A unit-speed plane rotation has a complex eigenbasis with weights $`1,-1,0`$, with one eigenline of weight $`1`$ and one of weight $`-1`$. Each exterior weight is the sum of a subset of these weights and belongs to $`[-1,1]`$. For the paired curve the tensor weight is the first exterior weight plus $`d`$ times the second. For the doubled curve the tensor weight is twice the first exterior weight. In each case the tensor basis diagonalizes the imaginary differential, whose eigenvalues are the negatives of the tensor weights. Their moduli are at most two. $`\square`$

**Corollary.** The same level bound holds for a family of generators each of which is, up to sign, a tangent of one of these curves.

**Proof.** Negating a tangent vector negates the imaginary differential and therefore preserves the moduli of its eigenvalues. Apply the proposition to every member of the family. $`\square`$
