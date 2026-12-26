---
id: unitary_shimura.type_c_exterior_tensor_weyl
title: Spherical Weyl multiplicity of the type C exterior tensor square
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_c_compact_normalizer
- unitary_shimura.type_c_exterior_tensor_diagonal
- unitary_shimura.spherical_multiplicity_dual_invariants
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCExteriorTensorWeyl
  declarations:
  - Langlands.RealCoveringGroups.typeCCompactExteriorTensorFixedEquiv
  - Langlands.RealCoveringGroups.signedSubsetRepresentationSelfDual
  - Langlands.RealCoveringGroups.typeCCompactExteriorTensorSphericalEquiv
verification:
  alignment: pending
---

# Spherical Weyl multiplicity of the type C exterior tensor square

**Proposition.** Let $`K`$ be the orthogonal compact subgroup of the
standard real symplectic group, and let $`A`$ be its split diagonal
Cartan. For each integer $`k\geq 0`$, the action of $`N_K(A)/(A\cap K)`$
on the spherical multiplicity of the tensor square of the $`k`$th
exterior power of the defining complex $`K`$-module is the signed
subset representation of degree $`k`$. It is irreducible for $`kleq n`$.

**Proof.** Taking diagonal coordinates identifies the compact Cartan
invariants with functions on the $`k`$-element subsets. On the
normalizer, the diagonal coordinate map intertwines the exterior
tensor action with the signed subset action for the squared column
phases. These phases give the signed permutation attached to the
normalizer class. The spherical multiplicity is the contragredient
of the fixed representation. The coordinate bilinear form on the
subset space is nondegenerate and invariant under the signed subset
action, since the sign on each coordinate occurs twice and the
coordinates are permuted. This identifies the contragredient with
the same signed subset representation. Its irreducibility in the stated
range is the signed subset irreducibility theorem. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCExteriorTensorWeyl.lean#L197) includes supplementary proofs for this entry.
