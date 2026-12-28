---
id: harish_chandra.real_directions_span
title: Complex span of the real infinitesimal actions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealDirectionsSpan
  declarations:
  - Langlands.HarishChandra.real_directions_span
---

# Complex span of the real infinitesimal actions

**Lemma.** For every real vector space $`\mathfrak g_0`$, the vectors $`1\otimes X`$ with $`X\in\mathfrak g_0`$ span $`\mathbb C\otimes_{\mathbb R}\mathfrak g_0`$ over $`\mathbb C`$.

**Proof.** Every pure tensor $`z\otimes X`$ is the multiple $`z(1\otimes X)`$. Pure tensors span the tensor product. $`\square`$
