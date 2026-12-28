---
id: harish_chandra.half_trace_change
title: Transport of the normalizing character
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.HalfTraceChange
  declarations:
  - Langlands.HarishChandra.Parabolic.halfTrace_change
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Transport of the normalizing character

**Lemma.** Let $`r:\mathfrak p\to\mathfrak l`$ and
$`r':\mathfrak p'\to\mathfrak l'`$ be Levi projections. If a Lie
isomorphism $`u:\mathfrak p'\to\mathfrak p`$ maps $`\ker r'`$ onto
$`\ker r`$, then

$$
  \rho_P(uY)=\rho_{P'}(Y)\qquad(Y\in\mathfrak p').
$$

**Proof.** Restriction gives an isomorphism of the two kernels.
It conjugates $`\mathrm{ad}(Y)|_{\ker r'}`$ to
$`\mathrm{ad}(uY)|_{\ker r}`$. Take half the trace. $`\square`$
