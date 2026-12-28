---
id: harish_chandra.relative_lower_ray
title: Descent of a relative weight along the lower ray
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.joint_shifts
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RelativeLowerRay
  declarations:
  - Langlands.HarishChandra.Jacquet.relative_lower_ray
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Descent of a relative weight along the lower ray

Let $`\mathfrak n`$ be a finite-dimensional nilpotent complex Lie algebra. Suppose $`Y`$ is a finitely generated $`U(\mathfrak n)`$-module with action $`\tau`$. Let $`T_s`$ span the same space of endomorphisms as $`\tau(\mathfrak n)`$. Suppose $`[C,T_s]=\beta_sT_s`$ with $`\beta_s\ge0`$, and $`U\subset Y`$ is stable under $`C`$ and all $`T_s`$.

**Lemma.** Suppose $`f`$ is nonzero on $`U`$, $`f(T_s U)=0`$ and $`fC=\chi f`$ on $`U`$. Then $`Y/\mathfrak nY`$ has an ordinary eigenform for $`C`$ of weight $`\chi-r`$ for some $`r\ge0`$.

**Proof.** By the span equality the two conditions on $`T_s`$ hold for the whole nilradical, namely invariance of $`U`$ and vanishing of $`f`$ on $`\mathfrak nU`$. Apply the simultaneous shift theorem with the single grading $`C`$. The sum of subtracted roots is a nonnegative real number. $`\square`$
