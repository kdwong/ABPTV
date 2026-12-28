---
id: harish_chandra.extremal_projection
title: Projection onto compact types meeting the simple head and socle
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.projected_hom
- harish_chandra.long_comparison
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ExtremalProjection
  declarations:
  - Langlands.HarishChandra.extremal_projection
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Projection onto compact types meeting the simple head and socle

Let $`T:V\to V'`$ span the morphism space, with greatest proper
kernel and least nonzero image. Fix $`u,f`$ with $`f(Tu)\ne0`$.
Choose a common finite projection onto compact types containing
$`u`$, commuting with $`T`$ in the two compact realizations. The
coefficient at $`u,f`$ determines every solution of the projected
equations at this parameter.

**Proof.** The projected source generates because $`u`$ lies
outside the greatest proper submodule. The translated target
projection separates because the submodule it kills cannot
contain $`Tu`$. Lift the projected morphism to a morphism on
the full modules. Its distinguished coefficient determines
its scalar, and projection recovers the original map. $`\square`$
