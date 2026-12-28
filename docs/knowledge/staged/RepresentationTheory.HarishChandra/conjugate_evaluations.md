---
id: harish_chandra.conjugate_evaluations
title: An antilinear equivalence determined by compact evaluations
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_realization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.ConjugateEvaluations
  declarations:
  - Langlands.HarishChandra.Parabolic.conjugate_evaluations
---

# An antilinear equivalence determined by compact evaluations

**Lemma.** Let $`p:V\to E`$ and $`q:W\to F`$ be linear maps. Let $`C`$ act linearly on $`V,W`$ and suppose the translates by $`C`$ of each evaluation separate its domain. Let $`D:E\to F`$ be a conjugate-linear equivalence. Suppose the functions $`k\mapsto q(kw)`$, $`w\in W`$, are exactly the functions $`k\mapsto D(p(kv))`$, $`v\in V`$. Then there is a conjugate-linear equivalence $`S:V\to W`$ commuting with $`C`$ and satisfying $`qS=Dp`$.

**Proof.** For each $`v`$ there is a unique $`Sv`$ with $`q(kSv)=D(p(kv))`$ for all $`k`$. Separation by the translates of $`q`$ gives additivity and conjugate linearity. Separation by the translates of $`p`$ gives injectivity, and equality of the two sets of functions gives surjectivity. Substitution of $`kh`$ for $`k`$ gives $`S(hv)=hS(v)`$. Evaluation at $`1`$ gives the last assertion. $`\square`$
