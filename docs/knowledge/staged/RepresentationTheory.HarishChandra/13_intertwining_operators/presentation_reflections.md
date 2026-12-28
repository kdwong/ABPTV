---
id: unitary_shimura.presentation_reflections
title: Simple reflections and their restricted root spaces
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- unitary_shimura.cartan_presentation
- unitary_shimura.split_variables
- unitary_shimura.restricted_perturbation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PresentationReflections
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.simple_reflection_coordinates
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.simple_root_space
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.simple_root_space
---

# Simple reflections and their restricted root spaces

For the assertions concerning a Cartan presentation it suffices to retain
only the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]].

**Lemma.** Let $`R`$ be a reduced crystallographic root system,
$`b`$ a base and $`\alpha`$ a simple root. On real split coordinates
$`v`$ the reflection acts by $`v\mapsto v\circ s_\alpha`$.
It fixes $`v`$ if $`v(\alpha)=0`$. It changes the value at
$`\alpha`$ to its negative and carries every other positive
root to a positive root. In a Cartan presentation the value
$`v(\alpha)`$ occurs as an actual simultaneous weight in
$`\mathfrak g`$.

**Proof.** Evaluate the reflection formula
$`s_\alpha x=x-\langle x,\alpha^\vee\rangle\alpha`$ on $`v`$.
For the sign assertion use the permutation of the positive
roots distinct from $`\alpha`$ under a simple reflection.
For occurrence, the presentation supplies a complex root
restricting to $`\alpha`$. A nonzero vector of its root space
has nonzero image in $`\mathfrak g`$ by injectivity of the
semisimple inclusion. The root space equation gives the
assertion on evaluating at the real split coordinates.
$`\square`$
