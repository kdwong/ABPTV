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

The Lean declaration constructs the compatible split Cartan for the given
Borel and verifies these bijections and the scalar actions on their
representatives. Its transitive axioms are `propext`, `Classical.choice`,
and `Quot.sound`.
