---
id: harish_chandra.finite_generation_equiv
title: Finite generation and change of realization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.lie_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteGenerationEquiv
  declarations:
  - Langlands.HarishChandra.finite_generation_equiv
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation and change of realization

**Lemma.** Let $`V,W`$ be representations of a Lie algebra on complex vector spaces equipped with actions of a group. For any simultaneous equivalence $`V\to W`$, if $`V`$ is finitely generated over the enveloping algebra then $`W`$ is finitely generated.

**Proof.** Take the images of a finite generating set. The inverse image of any Lie submodule containing the images is a Lie submodule containing all the generators and hence is the whole source. Apply surjectivity. $`\square`$
