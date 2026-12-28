---
id: harish_chandra.real_trace_complex
title: The real trace of a complex endomorphism and the trace on the dual
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_dual_metric
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealTraceComplex
  declarations:
  - Langlands.HarishChandra.Casimir.real_trace_complex
  - Langlands.HarishChandra.Casimir.dual_square_trace
---

# The real trace of a complex endomorphism and the trace on the dual

**Lemma.** For a complex linear endomorphism $T$ of a finite dimensional complex space $V$, its trace as a real linear map is $2\operatorname{Re}\operatorname{tr}_{\mathbb C}T$. For a real linear endomorphism $S$ in finite dimension, $\operatorname{tr}((S^t)^2)=\operatorname{tr}(S^2)$, where $S^t$ denotes the transpose on the real dual.

**Proof.** Use the real basis furnished by a complex basis and its multiples by $\mathrm i$. The two diagonal entries contributed by any one basis member are the real parts of the corresponding complex diagonal entry. The equality on the dual follows by writing $S^2$ in a basis and $(S^t)^2$ in the dual basis. $\square$
