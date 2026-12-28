---
id: harish_chandra.central_system
title: Standard systems under a common central character
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_action
- harish_chandra.standard_system
- harish_chandra.regular_along
- harish_chandra.rational_cocycle
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.CentralSystem
  declarations:
  - Langlands.HarishChandra.central_line
  - Langlands.HarishChandra.IsStandardSystem.central
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Standard systems under a common central character

**Proposition.** Let $`r:\mathfrak g_1\to\mathfrak g`$ be a surjective
Lie map. For each parameter $`z`$ choose a character $`\lambda_z`$ of
$`\mathfrak g_1`$, the same for every parabolic. Inflating the actions
by $`r`$ and adding $`\lambda_z`$ times the identity preserves a system
of standard intertwining operators, including its specialization lines
and its simultaneous rational cocycle. It also preserves any assertion
that a given operator spans the full space of intertwiners with a
unique scalar.

**Proof.** The Lie intertwining equation for every compact morphism
is unchanged by [[node:harish_chandra.central_action]]. The functions
whose regularity is tested on each vector and linear form are unchanged
as well. Use the same regular representatives on the same sets in
both directions. The scalar assertion follows by descent and the
rational cocycle remains valid with its original coefficients.
$`\square`$
