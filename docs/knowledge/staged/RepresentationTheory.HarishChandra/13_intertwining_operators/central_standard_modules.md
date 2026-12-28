---
id: unitary_shimura.central_standard_modules
title: Standard modules for an arbitrary irreducible admissible action on the enlarged Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_grading_line
- unitary_shimura.reductive_standard_modules
- unitary_shimura.restricted_standard_modules
- harish_chandra.central_decomposition
- harish_chandra.central_inducing_character
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.CentralStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.central_standard_modules
---

# Standard modules for an arbitrary irreducible admissible action on the enlarged Levi

**Theorem.** Retain the restricted chamber, positivity, normalized exponent, Iwasawa, and relative wall hypotheses of the simultaneous theorem after restriction to the sections of compatible central splittings of the ambient and Levi pairs. Assume a compatible projection of the parabolics with unchanged nilradicals. Let the enlarged Levi action be any irreducible admissible action, and let the enlarged family of inducing characters be invariant under the compact Levi and zero on its Lie algebra. There is a simultaneous system of compact inductions for these actions and characters, with the asserted length-additive Weyl product identities. The long map has greatest proper kernel equal to the radical of the standard module and least nonzero image equal to the socle of its opposite. It induces an isomorphism from the simple head onto the simple socle, spans the space of maps to the opposite, and identifies every simple quotient with its range.

**Proof.** The scalar character on the central ideal and irreducibility upon restriction follow from the central decomposition proposition. Restrict the inducing characters along the Levi section. The preceding extension lemma supplies one and the same scalar correction for every parabolic. Apply the theorem on scalar extensions to the restricted family and use the description of the head and socle by the greatest proper and least nonzero submodules. $`\square`$
