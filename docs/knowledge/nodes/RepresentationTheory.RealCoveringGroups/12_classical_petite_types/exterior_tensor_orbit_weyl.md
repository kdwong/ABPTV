---
id: unitary_shimura.exterior_tensor_orbit_weyl
title: Weyl action on the diagonal image of a compact exterior tensor orbit
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_compact_weyl
- unitary_shimura.exterior_tensor_orbit_deletion
- unitary_shimura.exterior_tensor_orbit_middle
- unitary_shimura.exterior_tensor_sign_invariants
- unitary_shimura.two_row_polytabloids
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitWeyl
  declarations:
  - Langlands.RealCoveringGroups.exteriorTensorDiagonal_intertwines_signedPermutation
  - Langlands.RealCoveringGroups.typeACompactNormalizer_denominator_range
  - Langlands.RealCoveringGroups.exteriorTensorDiagonal_intertwines_typeACompactNormalizer
  - Langlands.RealCoveringGroups.typeACompactExteriorTensorOrbitWeylRepresentation
  - Langlands.RealCoveringGroups.typeACompactExteriorTensorOrbitWeylDiagonal
  - Langlands.RealCoveringGroups.typeACompactExteriorTensorOrbitWeylDiagonal_surjective
  - Langlands.RealCoveringGroups.typeACompactExteriorTensorOrbitWeylEquiv
  - Langlands.RealCoveringGroups.typeACompactExteriorTensorOrbitWeylEquiv_of_card_le
verification:
  alignment: pending
---

# Weyl action on the diagonal image of a compact exterior tensor orbit

Let $`G=\mathrm{SL}(n,\mathbb R)`$, $`K=\mathrm{SO}(n)`$, and
let $`A`$ be the determinant-one diagonal Cartan in $`G`$. Set $`M=K\cap A`$.
For $`1\leq r`$ and $`2r\leq n`$, choose distinct coordinate pairs
$`(a_j,b_j)`$ and scalars $`c_j`$ with $`c_j^2=-1`$. Let $`w`$ be the wedge
of the $`r`$ vectors $`e_{a_j}+c_j e_{b_j}`$, and let $`L`$ be the span
of the $`K`$-orbit of $`w\otimes w`$.

**Proposition.** The diagonal projection $`L^M\to\ker D_r`$ is a
surjective intertwiner for the identification of $`N_K(A)/M`$ with
$`S_n`$, where $`D_r`$ is subset deletion. It is a Weyl equivalence for every $`2r\leq n`$.

**Proof.** The subgroup $`M`$ is the group of determinant-one diagonal
signs. The compact normalizer acts by signed permutations, and the
denominator $`M`$ acts trivially on $`L^M`$. A signed permutation with
underlying permutation $`\sigma`$ takes $`e_S`$ to $`\epsilon_S e_{\sigma S}`$,
where $`\epsilon_S^2=1`$. On $`e_S\otimes e_T`$ it has coefficient
$`\epsilon_S\epsilon_T`$ and index $`(\sigma S,\sigma T)`$. A diagonal
index remains diagonal with coefficient one. An unequal pair of
indices remains unequal. Consequently the diagonal projection
intertwines the action with the permutation of subsets.

The diagonal image theorem identifies the image with $`\ker D_r`$.
For $`2r<n`$ the fixed coordinates are supported only on diagonal
indices, so the projection is also injective. In middle degree the
[[node:unitary_shimura.exterior_tensor_orbit_middle|complementary-coordinate relation]] gives injectivity. $`\square`$
