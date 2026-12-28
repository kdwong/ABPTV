---
id: unitary_shimura.exterior_tensor_compact_orbit
title: Polytabloids in an isotropic compact exterior tensor orbit
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.exterior_tensor_sign_invariants
- unitary_shimura.two_row_polytabloids
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729 and Lemma 12.1
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit
  declarations:
  - Langlands.RealCoveringGroups.determinantOneDiagonalSigns
  - Langlands.RealCoveringGroups.diagonalSignsToSpecialOrthogonal
  - Langlands.RealCoveringGroups.mem_diagonalSignsToSpecialOrthogonal_range_iff
  - Langlands.RealCoveringGroups.compactExteriorPowerRepresentation
  - Langlands.RealCoveringGroups.compactExteriorTensorRepresentation
  - Langlands.RealCoveringGroups.compactExteriorTensorSignRepresentation
  - Langlands.RealCoveringGroups.compactExteriorTensorOrbitSpan
  - Langlands.RealCoveringGroups.mem_compactExteriorTensorSign_invariants_iff
  - Langlands.RealCoveringGroups.exteriorTensorDiagonal_injOn_sign_invariants
  - Langlands.RealCoveringGroups.coordinatePairWedge
  - Langlands.RealCoveringGroups.subsetDeletion_ker_le_diagonal_compactExteriorTensorOrbitInvariants
verification:
  alignment: pending
---

# Polytabloids in an isotropic compact exterior tensor orbit

Let $`K=\mathrm{SO}(n)`$ act on $`\bigwedge^r\mathbb C^n`$
through the complexification of its coordinate representation. Let $`M`$
be the subgroup of determinant-one diagonal sign matrices in $`K`$.
It is the centralizer in $`K`$ of the positive determinant-one diagonal
matrices. Let $`d`$ denote the map taking the diagonal coordinates of the
tensor square in the basis of coordinate wedges.

**Proposition.** Assume $`1\leq r`$ and $`2r\leq n`$. Let $`w`$ be a
wedge of vectors $`e_{a_j}+c_j e_{b_j}`$ with all $`2r`$ indices distinct
and $`c_j^2=-1`$. If $`L`$ is the span of the $`K`$-orbit of $`w\otimes w`$,
then $`d(L^M)`$ contains the kernel of subset deletion. If $`2r<n`$,
the map $`d`$ is injective on the full $`M`$-fixed tensor square.

**Proof.** A permutation of the coordinates can take the ordered pairs
in $`w`$ to any prescribed list of ordered disjoint pairs. A coordinate
sign corrects its determinant to one. The resulting wedge has the same
prescribed form up to a sign and with each $`c_j`$ possibly changed in sign.
The diagonal of its tensor square is the two-row polytabloid for those
pairs. Averaging over $`M`$ leaves the diagonal unchanged and gives a
tensor in $`L^M`$. The two-row polytabloids span the deletion kernel.
For the injectivity assertion, the $`M`$-fixed tensor coefficients are
supported on equal or complementary pairs of subsets. Complementary
pairs of size $`r`$ can occur only when $`2r=n`$. $`\square`$
