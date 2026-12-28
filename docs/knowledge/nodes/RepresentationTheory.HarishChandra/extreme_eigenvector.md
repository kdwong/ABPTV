---
id: harish_chandra.extreme_eigenvector
title: An eigenvector of minimum real weight
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.common_eigenform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.ExtremeEigenvector
  declarations:
  - Langlands.HarishChandra.Osborne.extreme_eigenvector
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An eigenvector of minimum real weight

**Lemma.** Let $`W`$ be a nonzero finite-dimensional invariant subspace for an endomorphism $`D`$ of a complex vector space. There exists an eigenvector $`v\in W`$, $`v\ne0`$, such that every endomorphism $`T`$ preserving $`W`$ and satisfying $`TD-DT=cT`$ with $`\mathrm{Re}c>0`$ kills $`v`$.

**Proof.** Choose an eigenvalue $`\lambda`$ of $`D|_W`$ of least real part and a corresponding eigenvector $`v`$. If $`Tv\ne0`$, then $`Tv`$ has eigenvalue $`\lambda-c`$, a contradiction. $`\square`$
