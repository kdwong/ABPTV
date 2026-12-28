---
id: harish_chandra.annihilator_evaluation
title: Surjectivity of evaluation on the annihilator of a proper submodule
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dual_separation
- harish_chandra.parabolic_covariance
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.AnnihilatorEvaluation
  declarations:
  - Langlands.HarishChandra.Jacquet.annihilator_evaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Surjectivity of evaluation on the annihilator of a proper submodule

Let $`C\subsetneq V`$ be a proper submodule. Let $`q:V^\vee\to E`$
be equivariant for a submonoid and have separating translates
by the full action. Suppose $`E`$ is irreducible for that
submonoid. Then $`q(C^\perp\cap V^\vee)=E`$.

**Proof.** The annihilator is nonzero by separation and is
stable for the full action. The restricted map therefore
cannot vanish identically. Its image is an invariant subspace
of the irreducible target, as required. $`\square`$
