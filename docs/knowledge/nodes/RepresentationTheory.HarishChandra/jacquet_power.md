---
id: harish_chandra.jacquet_power
title: Powers of the nilradical on a module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower
  declarations:
  - Langlands.HarishChandra.Jacquet.power
  - Langlands.HarishChandra.Jacquet.apply_mem
  - Langlands.HarishChandra.Jacquet.power_le
  - Langlands.HarishChandra.Jacquet.antitone
  - Langlands.HarishChandra.Jacquet.power_mono_span
  - Langlands.HarishChandra.Jacquet.power_eq_of_span
  - Langlands.HarishChandra.Jacquet.stable
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Powers of the nilradical on a module

**Definition.** Let $`V`$ be a complex vector space and let $`\mathcal N\subset\mathrm{End}_{\mathbb C} V`$. Define $`\mathcal N^0 V=V`$ and $`\mathcal N^{k+1} V=\sum_{Y\in\mathcal N}Y(\mathcal N^k V)`$. For the action of a nilradical this is the ordinary filtration by powers of the augmentation ideal of its enveloping algebra.

**Lemma.** These spaces decrease with $`k`$ and depend only on the span of $`\mathcal N`$. An endomorphism $`A`$ such that $`[A,Y]`$ is in that span for every $`Y\in\mathcal N`$ preserves every $`\mathcal N^k V`$.

**Proof.** The defining sum gives $`Y\mathcal N^k V\subset\mathcal N^{k+1} V`$. Inclusions of spans give inclusions at every degree by induction and linearity in $`Y`$. The decreasing property follows by induction starting from $`\mathcal N V\subset V`$. If $`v\in\mathcal N^k V`$ then $`A(Yv)=Y(Av)+[A,Y]v`$. Both terms belong to $`\mathcal N^{k+1} V`$ by the induction hypothesis and linearity. $`\square`$
