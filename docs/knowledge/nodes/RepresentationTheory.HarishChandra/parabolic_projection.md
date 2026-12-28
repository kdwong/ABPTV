---
id: harish_chandra.parabolic_projection
title: Projections preserving the nilradical
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.half_trace_change
- harish_chandra.pair_projection
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicProjection
  declarations:
  - Langlands.HarishChandra.Parabolic.ParabolicProjection
  - Langlands.HarishChandra.Parabolic.ParabolicProjection.trace
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Projections preserving the nilradical

**Definition.** Let $`r:\mathfrak g_1\to\mathfrak g`$ and
$`s:\mathfrak l_1\to\mathfrak l`$ be Lie homomorphisms. For
parabolics $`\mathfrak p_1,\mathfrak p`$ with respective Levi
projections $`q_1,q`$, a parabolic projection is a Lie homomorphism
$`u:\mathfrak p_1\to\mathfrak p`$ inducing $`r`$ on the included
parabolics, satisfying $`qu=sq_1`$, and restricting to an
isomorphism $`a:\ker q_1\to\ker q`$ of vector spaces.

**Lemma.** For every $`X\in\mathfrak p_1`$ the half trace at $`X`$
equals the half trace at $`uX`$.

**Proof.** Since $`u`$ is a Lie homomorphism,
$`a\mathrm{ad}(X)|_{\ker q_1}a^{-1}= \mathrm{ad}(uX)|_{\ker q}`$. Take half the trace. $`\square`$
