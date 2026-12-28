---
id: unitary_shimura.exterior_tensor_smooth
title: Smoothness and spectral level of compact exterior tensor orbit spans
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.exterior_tensor_compact_orbit
- unitary_shimura.compact_type_level
- unitary_shimura.linear_pseudospherical_criteria
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSmooth
  declarations:
  - Langlands.RealCoveringGroups.matrixExteriorPowerRepresentation
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_tprod_matrixExteriorPowers
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_matrixExteriorTensorOfDegrees
  - Langlands.RealCoveringGroups.matrixExteriorTensorProductRepresentation
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_matrixExteriorTensorProduct
  - Langlands.RealCoveringGroups.matrixExteriorTensorRepresentation
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_matrixExteriorTensor
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_compactExteriorTensor_comp
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_compactExteriorTensorOrbit_comp
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_compactExteriorTensorOrbit_comp
  - Langlands.RealCoveringGroups.matrixExteriorTensorOfDegrees
verification:
  alignment: pending
---

# Smoothness and spectral level of compact exterior tensor orbit spans

**Proposition.** Let $`r`$ and $`s`$ be complex matrix representations of a Lie group, with smooth matrix entries. For any nonnegative integers $`j,k`$, the tensor product $`\bigwedge^j r\otimes\bigwedge^k s`$ is smooth.

**Proof.** In a coordinate exterior basis each matrix coefficient is a minor of the defining matrix. In the tensor basis each coefficient is the product of one minor from each factor. These coefficients are therefore smooth. $`\square`$

**Proposition.** Let $`\Gamma`$ be a group with a real manifold structure,
and let $`r\colon\Gamma\to\mathrm{SO}(n)`$ be a group homomorphism.
Suppose that $`g\mapsto r(g)_{ab}`$ is smooth for every $`a,b`$. For every
$`j\geq 0`$, the action of $`\Gamma`$ on
$`\bigwedge^j\mathbb C^n\otimes\bigwedge^j\mathbb C^n`$ through $`r`$ is
smooth. For any tensor $`x`$ in this space, the restriction of this action
to the span of the $`\mathrm{SO}(n)`$-orbit of $`x`$ is smooth.
Relative to any family of tangent vectors at the identity of $`\Gamma`$,
every upper bound on the level of the ambient representation is also
an upper bound on the level of the orbit span.

**Proof.** In the coordinate exterior basis, the coefficients of the
action on $`\bigwedge^j\mathbb C^n`$ are minors of the complexification
of $`r(g)`$. In the tensor product basis, each coefficient is the
product of two such minors. Every coordinate of every orbit map is
therefore a finite linear combination of smooth functions. The orbit
span is invariant, and its inclusion into the ambient space is an
injective intertwiner. Smoothness follows from the injective
intertwining comparison for orbit maps. The differential intertwines
under the same inclusion. Thus every eigenvalue occurring on the
orbit span occurs on the ambient tensor space, which proves the level
bound. $`\square`$

**Proposition.** Let $`r,s`$ be two complex matrix representations of the same dimension on a group with a real manifold structure. If the entries of both representations are smooth, the tensor product of their exterior powers of any common degree is smooth.

**Proof.** Each matrix coefficient in an exterior basis is a minor of the defining matrix. A tensor coefficient is a product of one such minor from each factor. Thus the matrix coefficients of the tensor product are smooth. $`\square`$
