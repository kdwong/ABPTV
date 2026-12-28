---
id: unitary_shimura.relative_chambers
title: Chambers as signs of the distinct walls
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.relative_walls
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeChambers
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SignChamber
  - Langlands.RealCoveringGroups.StandardIntegral.SignChamber.exists_point
  - Langlands.RealCoveringGroups.StandardIntegral.SignChamber.of_regular
  - Langlands.RealCoveringGroups.StandardIntegral.SignChamber.ends
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Chambers as signs of the distinct walls

For a finite arrangement of linear forms let a chamber be a set
of forms negative at a point where no form vanishes. The
map sending a chamber to its set of negative forms is injective
and its image consists of all the sign patterns at regular points.
If all forms take value one at $`p`$, the empty and full sign
patterns occur.

**Proof.** The first assertion is the definition of this
realization of the chambers. For the second take $`p`$ and
$`-p`$. $`\square`$
