---
id: unitary_shimura.original_pseudospherical_class_bijections
title: Pseudospherical class bijections at fixed infinitesimal character
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.original_distinguished_constituent
- unitary_shimura.harish_chandra_modules
- unitary_shimura.infinitesimal_character
- unitary_shimura.distinguished_factor
- unitary_shimura.pseudospherical_extension
- unitary_shimura.pseudospherical_central_character_transfer
- unitary_shimura.original_pseudospherical_central_character_bijection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalClassBijections
  declarations:
  - Langlands.RealCoveringGroups.exists_original_pseudospherical_class_bijections
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.6, pp. 718–719, with the corrected exclusions in part (4)
---

# Pseudospherical class bijections at fixed infinitesimal character

The statement and proof are given in [[result:5.6]]. For the original Borel
and connected double cover, restriction identifies genuine pseudospherical
compact classes with their inducing Cartan classes. At each normalized
infinitesimal character, occurrence identifies the compact classes with the
irreducible genuine pseudospherical Harish-Chandra classes. The inverse
correspondence sends an inducing class to its distinguished constituent of
[[result:5.5]]. Under the corrected exclusions of [[result:5.1]], the
global central character gives bijections from all three sets of classes
to the genuine characters of the covering group's centre.

Fix a [[node:unitary_shimura.harish_chandra_modules|complexification]]
$`r:\widetilde K\to K_{\mathbb C}`$ of the compact subgroup of the given cover.
The classes on the Harish-Chandra side are taken for the algebraic pair.
The compact types and the action of the central kernel are read on
restriction along $`r`$. The nonidentity element of the kernel acts by $`-1`$.

**Proof.** The distinguished quotient of [[result:5.5]] has a unique
rational extension to the complexified compact group. Since $`r`$ has
Zariski dense image, a linear map between two such extensions intertwines
their rational actions if it intertwines the restrictions. Indeed, for
each vector and each linear functional the difference of the two matrix
coefficients is regular and vanishes on the image of $`r`$. Thus the
fixed-character uniqueness and compact-type recovery in [[result:5.6]]
give inverse maps on the indicated classes. Central elements act on the
quotient by the same scalars as on the inducing type. Applying the
corrected restriction theorem of [[result:5.1]] proves the assertion
about central characters. $`\square`$
