---
id: harish_chandra.induction_traces
title: Scalar action of covariant traces on normalized induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.scalar_trace_family
- harish_chandra.grading_line
- harish_chandra.grading_character
- harish_chandra.is_compact_family
- harish_chandra.compact_restriction
- harish_chandra.trace_naturality
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InductionTraces
  declarations:
  - Langlands.HarishChandra.Parabolic.induction_traces
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Scalar action of covariant traces on normalized induction

**Theorem.** Let $`P,\bar P`$ be opposite algebraic parabolic splittings with common Levi, admitting the symmetric decomposition, compact orthogonality and stabilizer hypotheses of the grading line theorem. Let $`E`$ be irreducible admissible, and let $`\nu`$ be a compact-invariant Levi character trivial on the compact Lie algebra. If $`\sigma`$ is the differential of $`I_P(E,\nu)`$, then $`\mathrm{tr}(\sigma(A)^d)`$ acts by a scalar for every covariant matrix $`A`$ and every $`d\geq0`$.

**Proof.** Extend $`\nu`$ to the affine line with slope given by the Killing functional of the grading element. Take the normalized compact family with fixed evaluation. Its compact action is admissible, the word coefficients are polynomial, and the joint action is generically simple by the grading line theorem. Scalarity follows along the entire line. Transport to the normalized induction at zero by the comparison with the compact realization and naturality of traces. $`\square`$
