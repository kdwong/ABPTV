---
id: unitary_shimura.presentation_fixed_face
title: Pointwise fixation of the linear span of the restricted face
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- harish_chandra.inner_fixed_face
- unitary_shimura.chamber_coordinates
- unitary_shimura.vanishing_restrictions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PresentationFixedFace
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.fixed_face
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.fixed_face
---

# Pointwise fixation of the linear span of the restricted face

For the assertions concerning a Cartan presentation it suffices to retain
only the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]].

## Statement

Let $`C`$ be a Cartan presentation with real split map $`D`$ into $`\mathfrak g`$. Let $`x`$ be dominant with vanishing simple roots precisely $`J`$. Suppose $`k\in K`$ satisfies $`\mathrm{Ad}(k)D(x)=D(x)`$. Then $`\mathrm{Ad}(k)D(y)=D(y)`$ for every $`y`$ on which all members of $`J`$ vanish.

## Proof

**Proof.** Restrict the compact adjoint action to the embedded semisimple ideal, on which it is inner. Relative to a compatible absolute base, every simple restriction is zero or a nonnegative multiple of a positive restricted root. Thus the Cartan lift of $`D(x)`$ is dominant, and all absolute roots vanishing there also vanish on the lift of $`D(y)`$ by the vanishing theorem for restricted faces. Both lifts have real root values. Apply the pointwise stabilizer theorem for inner automorphisms and then the given embedding. $`\square`$
