---
id: unitary_shimura.central_unitary_restriction
title: Restriction of an irreducible unitarizable module to a real central section
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.central_generation
- harish_chandra.central_decomposition
- unitary_shimura.hermitian_harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CentralUnitaryRestriction
  declarations:
  - Langlands.RealCoveringGroups.central_unitary_restriction
---

# Restriction of an irreducible unitarizable module to a real central section

**Proposition.** Suppose that $`m:\mathfrak l_1\to\mathfrak l`$ is a split central projection of algebraic pairs with common compact group, that its section $`n`$ respects the real forms, and that $`(E,\tau,d_1)`$ is an irreducible unitarizable Harish-Chandra module for the larger pair. Then $`(E,\tau,d_1n)`$ is an irreducible unitarizable Harish-Chandra module. There is a Lie character $`\chi`$ vanishing on $`n\mathfrak l`$ such that $`d_1=(d_1 n)m+\chi\thinspace1_E`$.

**Proof.** The central decomposition gives the character, irreducibility, compatibility and finite multiplicities. Finite generation follows from the equality of the stable subspaces for the two Lie actions. Restrict a positive invariant form along the real section. Its invariance under the compact action and its positivity are unchanged. $`\square`$
