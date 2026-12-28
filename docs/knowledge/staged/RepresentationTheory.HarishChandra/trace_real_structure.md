---
id: harish_chandra.trace_real_structure
title: Reality of the trace of a real endomorphism
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_conjugation_fixed
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.TraceRealStructure
  declarations:
  - Langlands.HarishChandra.trace_real_structure
---

# Reality of the trace of a real endomorphism

**Lemma.** Let $`V`$ be a finite-dimensional complex vector space and $`\sigma:V\to V`$ a conjugate-linear involution. If $`T`$ is a complex-linear endomorphism commuting with $`\sigma`$, then $`\overline{\mathrm{tr}(T)}=\mathrm{tr}(T)`$.

**Proof.** Choose a basis $`e_i`$ with dual basis $`e_i^*`$. In addition to the usual decomposition $`T=\sum_i T(e_i)\otimes e_i^*`$, one has

$$
T=\sum_i\sigma(T(e_i))\otimes\bigl(v\mapsto\overline{e_i^*(\sigma v)}\bigr).
$$

Indeed, apply $`\sigma`$ to the basis expansion of $`T\sigma v`$. Taking the trace of the second expansion gives the complex conjugate of the trace of the first. $`\square`$
