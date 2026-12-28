---
id: unitary_shimura.type_c_compact_root_weights
title: Exterior weights of compact symplectic root rotations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.symplectic_coordinate_rotations
- unitary_shimura.symplectic_orthogonal_complex_action
- unitary_shimura.type_a_compact_plane_rotation
- unitary_shimura.exterior_tensor_rotation_level
- unitary_shimura.type_c_spherical_petite_realization
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactRootWeights
  declarations:
  - Langlands.RealCoveringGroups.typeCDifferenceRotation_weights
  - Langlands.RealCoveringGroups.typeCSumRotation_weights
  - Langlands.RealCoveringGroups.typeCStandardRootRotation_exteriorWeights
  - Langlands.RealCoveringGroups.symplecticCompactRoot_coefficient
  - Langlands.RealCoveringGroups.typeCCompactRootRotation_exteriorWeights
  - Langlands.RealCoveringGroups.signedSubsetWeylType_mem_typeCSphericalPetiteWeylConstituents_of_normalizedRootExponentials
verification:
  alignment: pending
---

# Exterior weights of compact symplectic root rotations

**Proposition.** Let $`K=\mathrm{Sp}(2n,\mathbb R)\cap \mathrm{O}(2n)`$, with its defining complex action on $`\mathbb C^n`$.
For distinct symplectic matrix positions $`p,q`$, write $`E_{p,q}`$ for
the standard symplectic root matrix with entry one at $`(p,q)`$.
Let $`c\in\mathbb R^\times`$ and suppose
$`\gamma(t)=\exp(t(cE_{p,q}-c^{-1}E_{q,p}))`$ belongs to $`K`$ for every
$`t\in\mathbb R`$. For every exterior degree, the weights of $`\gamma`$
on the exterior power of $`\mathbb C^n`$ lie in $`[-1,1]`$.

**Proof.** Write $`X=cE_{p,q}-c^{-1}E_{q,p}`$. Differentiating
$`\gamma(t)^{\mathsf T}\gamma(t)=1`$ at zero gives $`X^{\mathsf T}+X=0`$.
Transposition exchanges the two opposite root matrices, and their
$`(p,q)`$ entries are respectively one and zero. Hence $`c-c^{-1}=0`$.
It follows that $`c=1`$ or $`c=-1`$, so the curve is the standard root
rotation in one of the two orders.

For a long root the rotation acts by one coordinate phase
$`e^{it}`$ or $`e^{-it}`$ and fixes the other coordinates. For a
difference root its complex defining matrix is the real plane
rotation on two coordinates extended by the identity. Its two
nonzero weights are $`1`$ and $`-1`$. For a sum root, conjugation by
the quarter rotation on one coordinate gives the corresponding
difference-root rotation, so the weights are the same. Reversing
the parameter negates all weights. Each exterior weight is a
sum of weights on distinct basis vectors and hence lies in
$`[-1,1]`$. $`\square`$

**Corollary.** Suppose the real matrix entries on $`K`$ are smooth and
the prescribed compact root curves are smooth, pass through the
identity, and have the exponential form in the proposition. Then
the signed subset representation of degree $`k`$ occurs in the
spherical petite Weyl constituent set for every $`0\le k\le n`$.

**Proof.** The exterior weight bound gives level at most two
on the tensor square of the exterior power. The
[[node:unitary_shimura.type_c_spherical_petite_realization|spherical realization theorem]]
applies. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCCompactRootWeights.lean#L322) includes supplementary proofs for this entry.
