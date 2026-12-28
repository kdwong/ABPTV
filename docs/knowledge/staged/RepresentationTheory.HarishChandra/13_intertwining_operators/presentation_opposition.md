---
id: unitary_shimura.presentation_opposition
title: Opposite splittings are independent of the point of the restricted face
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.face_opposition
- unitary_shimura.presentation_fixed_face
- unitary_shimura.minimal_relative_weights
- unitary_shimura.positive_parameter
- unitary_shimura.chamber_involution
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PresentationOpposition
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.face_opposition
---

# Opposite splittings are independent of the point of the restricted face

## Statement

Let $`C`$ be a Cartan presentation with real split map $`H`$ into the given Levi, and suppose a Lie algebra automorphism acts by negation on the real split directions. If $`x`$ and $`y`$ lie in the relatively open face of the given base determined by $`J`$, any two parabolic splittings for this Levi opposite with respect to $`H(x)`$ are opposite with respect to $`H(y)`$.

## Proof

**Proof.** The simultaneous weights lie on restricted root lines. For a positive restricted root $`\alpha`$, both $`\alpha(x)`$ and $`\alpha(y)`$ vanish if $`\alpha`$ lies in the span of $`J`$, and both are strictly positive otherwise. The compact Levi fixes $`H(x)`$ by opposition, hence also $`H(y)`$ by pointwise fixation of the face. The relative opposition theorem now applies. $`\square`$
