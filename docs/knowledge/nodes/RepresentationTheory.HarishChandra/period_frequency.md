---
id: harish_chandra.period_frequency
title: Integral frequencies of a periodic eigenfunction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.integral_directions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.PeriodFrequency
  declarations:
  - Langlands.HarishChandra.Casimir.period_frequency
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Integral frequencies of a periodic eigenfunction

**Lemma.** Let $`s\in\mathbb R`$ and $`f:\mathbb R\to\mathbb C`$ satisfy $`f'(t)=\sqrt{-1}\thinspace s f(t)`$ for every $`t`$. If $`f(2\pi)=f(0)\ne0`$, then $`s\in\mathbb Z`$.

**Proof.** The derivative of $`\exp(-\sqrt{-1}\thinspace s t)f(t)`$ vanishes. Comparing its values at zero and $`2\pi`$ gives $`\exp(-2\pi\sqrt{-1}\thinspace s)=1`$. The kernel of the complex exponential is $`2\pi\sqrt{-1}\thinspace\mathbb Z`$. $`\square`$
