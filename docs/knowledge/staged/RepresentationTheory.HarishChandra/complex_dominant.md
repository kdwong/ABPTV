---
id: harish_chandra.complex_dominant
title: Uniqueness in a closed Weyl chamber for a complex root pairing
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ComplexDominant
  declarations:
  - Langlands.HarishChandra.complex_dominant_eq
---

# Uniqueness in a closed Weyl chamber for a complex root pairing

**Lemma.** Let $`\Phi`$ be a finite reduced crystallographic root pairing over $`\mathbb C`$, with a base. Suppose $`\lambda`$ takes real nonnegative values on all positive coroots. If all positive coroots have nonnegative real part on $`w\lambda`$, then $`w\lambda=\lambda`$.

**Proof.** Induct on the length of $`w`$. If $`w\ne1`$, choose a simple root $`\alpha`$ with $`w\alpha<0`$. Since $`(w\lambda)((w\alpha)^\vee)=\lambda(\alpha^\vee)`$, the hypotheses imply $`\lambda(\alpha^\vee)=0`$. Hence $`s_\alpha\lambda=\lambda`$ while $`ws_\alpha`$ has smaller length. Induction proves the assertion. $`\square`$
