---
id: harish_chandra.evaluation_slope
title: Countability of relative equations with the evaluation slope
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.sample_divisibility
- harish_chandra.relative_torsion
- harish_chandra.scalar_samples
- harish_chandra.countable_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.EvaluationSlope
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.evaluation_slope
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Countability of relative equations with the evaluation slope

**Theorem.** In an affine compact realization as in §10, let
$`D\subseteq\mathbb C^\times`$. Suppose for each $`z\in D`$ there
is a nonzero form $`f_z`$. Suppose $`V=U'+S`$ with $`S`$ finite
dimensional, $`\ker q\subseteq U'`$ and $`f_z S=0`$. Assume the
relative equations and the radical condition of
[[node:harish_chandra.sample_divisibility]], with the relative
equations imposed on $`U'`$. Let $`J`$ be a set of Levi directions
with $`\eta(J)=0`$ and let $`A\subseteq V`$ be a subspace. Assume
$`f_z(\sigma_z(Y)A)=0`$ for each $`Y\in J`$ and
$`V=S+\ker q+\sum_{Y\in J}\sigma_0(Y)A`$. Then $`D`$ is countable.

**Proof.** Use $`\Phi,\phi,T`$ of [[node:harish_chandra.scalar_samples]].
The divisibility assertion of [[node:harish_chandra.sample_divisibility]]
and the rescaled equations give all hypotheses of
[[node:harish_chandra.relative_torsion]]. Consequently every
$`\phi(v)`$ has finite support. The compact induction is countably
spanned, so the nonzero forms occur at only countably many
parameters. $`\square`$
