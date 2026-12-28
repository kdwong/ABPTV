---
id: harish_chandra.evaluation_submodule
title: Evaluation of any nonzero submodule
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationSubmodule
  declarations:
  - Langlands.HarishChandra.PairInduction.evaluate_submodule
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Evaluation of any nonzero submodule

**Lemma.** Let $`j`$ specify the restriction of the two actions in
[[node:harish_chandra.pair_induction|algebraic pair induction]], and
let $`E`$ be irreducible for the restricted actions. Then evaluation
maps each nonzero submodule of the induced representation onto $`E`$.

**Proof.** The image is stable under the restricted actions. If
the image were zero then all translates of every vector in the
submodule would vanish under evaluation, so all the vectors would
be zero. Irreducibility gives surjectivity. $`\square`$
