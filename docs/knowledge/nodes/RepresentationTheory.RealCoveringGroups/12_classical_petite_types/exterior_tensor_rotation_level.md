---
id: unitary_shimura.exterior_tensor_rotation_level
title: Level of an exterior tensor square along plane rotations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.exterior_tensor_compact_orbit
- unitary_shimura.compact_type_level
- unitary_shimura.periodic_compact_spectrum
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorRotationLevel
  declarations:
  - Langlands.RealCoveringGroups.exteriorPower_eigenbasis_of_diagonal_curve
  - Langlands.RealCoveringGroups.exteriorTensorOfDegrees_eigenbasis_of_diagonal_curves
  - Langlands.RealCoveringGroups.imaginaryDifferential_apply_of_exponential_basis
  - Langlands.RealCoveringGroups.rotationSpectralNormBound_of_exponential_basis
  - Langlands.RealCoveringGroups.exteriorTensorProduct_eigenbasis_of_diagonal_curves
  - Langlands.RealCoveringGroups.subset_planeWeight_bounds
  - Langlands.RealCoveringGroups.subset_singleWeight_bounds
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_matrixExteriorTensorProduct_of_weights
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_matrixExteriorTensor_of_weights
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_exteriorTensor_comp_of_single_plane
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_exteriorTensor_of_single_plane
  - Langlands.RealCoveringGroups.imaginaryDifferential_matrixExteriorTensorOfDegrees_apply_basis
verification:
  alignment: pending
---

# Level of an exterior tensor square along plane rotations

**Lemma.** Let a smooth finite-dimensional complex representation act along a smooth curve through the identity by $`e^{im_jt}`$ on the elements of a basis, with $`m_j\in\mathbb Z`$. Then its imaginary differential acts on that basis by $`-m_j`$. If $`|m_j|\leq c`$ for every $`j`$, every eigenvalue of the imaginary differential has modulus at most $`c`$.

**Proof.** Differentiating the basis-vector identities at $`t=0`$ gives the diagonal coefficients $`im_j`$. Multiplication by $`i`$ gives $`-m_j`$. For any nonzero eigenvector, comparison in a nonzero basis coordinate identifies the eigenvalue with the corresponding diagonal coefficient. $`\square`$

**Proposition.** Let $`E=\mathbb C^n`$ be the complex coordinate
representation of $`\mathrm{SO}(n)`$. Suppose the representation
on $`\bigwedge^r E\otimes\bigwedge^r E`$ is smooth. For each smooth curve
$`\gamma`$ through the identity in a prescribed family, suppose there
is a basis in which $`\gamma(t)`$ acts by $`e^{it}`$ and $`e^{-it}`$ on two
distinct basis vectors and by one on the other basis vectors. Then the
level of the tensor square relative to the tangents of this family is
at most two.

**Proof.** For a fixed curve, assign the integers $`1,-1,0`$ to the basis
vectors according to their characters. An exterior basis vector has
character $`e^{imt}`$, where $`m`$ is the sum of the integers assigned
to its distinct factors. Thus $`-1\leq m\leq 1`$. A tensor of two
such basis vectors has character $`e^{i(m+m')t}`$. Differentiation at
zero gives $`i(m+m')`$ on that basis vector, so the imaginary
differential has eigenvalue $`-(m+m')`$. The exterior tensor basis
diagonalizes the imaginary differential, and every such eigenvalue
has absolute value at most two. $`\square`$


**Proposition.** Let a smooth curve through the identity act on a
complex defining representation with integer weights $`m_i`$ in a
common eigenbasis, so its characters are $`e^{im_it}`$. Fix an exterior
degree $`k`$. If every sum of $`k`$ distinct $`m_i`$ lies in $`[-1,1]`$,
the level of the exterior tensor square is at most two relative to
the tangent vector of the curve.

**Proof.** An exterior basis vector has weight equal to the sum of
the weights of its entries. A tensor of two such vectors has weight
equal to the sum of their exterior weights, which belongs to
$`[-2,2]`$. Differentiating the characters gives the stated bound on
the eigenvalues of the imaginary differential. The subset condition
holds if only one weight is nonzero and is equal to $`1`$, since a
subset contains that index at most once. $`\square`$

**Proposition.** Let two smooth complex matrix actions have integer weights along each rotation in a prescribed family of smooth curves through the identity. Fix an exterior degree and suppose every exterior weight in either factor belongs to $`[-1,1]`$. Then the tensor product of these exterior powers has level at most two.

**Proof.** In the tensor product of the two exterior eigenbases, the weights are sums of a weight of the first exterior power and a weight of the second. Differentiation at the identity yields the stated bound. $`\square`$
