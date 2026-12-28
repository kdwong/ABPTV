---
id: harish_chandra.opposition_half_sum
title: The half sum is invariant under opposition
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.half_sum_conjugation
- harish_chandra.trace_with_kernel
- harish_chandra.unimodular
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositionHalfSum
  declarations:
  - Langlands.HarishChandra.Parabolic.IsNilradicalHalfSum.opposition
---

# The half sum is invariant under opposition

**Proposition.** Write $`H_y`$ for the split directions in a
reductive Lie algebra $`\mathfrak l`$. Suppose that the spans of
$`N,M`$ and the common centralizer of the $`H_y`$ form a direct
sum equal to $`\mathfrak l`$. Suppose $`\mathrm{Ad}(k)`$
carries the first span to the second and
$`\mathrm{Ad}(k)H_y=-H_{D y}`$. If $`\rho_M`$ is the
adjoint half-trace weight on the first span, then
$`(D y)(\rho_M)=y(\rho_M)`$ for every $`y`$.

**Proof.** On the second span the operator
$`-\mathrm{ad}\thinspace H_{D y}`$ is conjugate by $`k`$ to the action
of $`H_y`$ on the first. Its half trace is therefore $`y(\rho_M)`$.
The trace of $`\mathrm{ad}\thinspace H_{D y}`$ on the whole reductive
algebra is zero. It vanishes on the centralizer. Additivity
identifies the preceding half trace with $`(D y)(\rho_M)`$.
$`\square`$
