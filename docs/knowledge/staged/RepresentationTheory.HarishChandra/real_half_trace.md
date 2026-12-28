---
id: harish_chandra.real_half_trace
title: Reality of the normalizing half-trace
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_real_structure
- harish_chandra.trace_real_structure
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RealHalfTrace
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.real_half_trace
---

# Reality of the normalizing half-trace

**Proposition.** For opposite parabolics graded by $`a`$, let $`S`$ be a conjugate-linear Lie involution of the ambient algebra fixing $`a`$. For every element $`X`$ of the first parabolic whose image in the ambient Lie algebra is fixed by $`S`$, the normalizing half-trace at $`X`$ is real.

**Proof.** The first nilradical is stable under $`S`$. Restrict $`S`$ to this nilradical via the injective parabolic inclusion. The resulting conjugate-linear involution commutes with the action of $`X`$, by the bracket identity. The complex trace of this action is therefore real by the trace lemma applied to $`\mathrm{ad}(X)`$ on the nilradical. The factor $`1/2`$ is real. $`\square`$
