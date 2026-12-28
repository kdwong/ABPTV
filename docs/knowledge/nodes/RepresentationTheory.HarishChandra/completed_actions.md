---
id: harish_chandra.completed_actions
title: Commuting and affine combinations of completed actions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.completed_grading
- harish_chandra.jacquet_completion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompletedActions
  declarations:
  - Langlands.HarishChandra.Jacquet.completed_component
  - Langlands.HarishChandra.Jacquet.completed_commute
  - Langlands.HarishChandra.Jacquet.completed_affine
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Commuting and affine combinations of completed actions

**Lemma.** If $`A`$ preserves a filtration $`U_j=N^jV`$, the value of its completion in degree $`j`$ on a vector represented there by $`v`$ is represented by $`Av`$. Commuting endomorphisms preserving these powers have commuting completions. The completion of $`A+tB`$ equals $`\widehat A+t\widehat B`$ whenever $`A`$ and $`B`$ preserve all powers.

**Proof.** The first assertion is the definition of the operator induced on each quotient. Apply it to the two orders of composition and to the linear combination. Equality on all components proves equality on the inverse limit. $`\square`$
