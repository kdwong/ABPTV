---
id: harish_chandra.uniform_mean_test
title: A common regular average detecting controlled coefficients
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_oscillation
- harish_chandra.compact_approximation
- harish_chandra.compact_real_form
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.UniformMeanTest
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.mean_test
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A common regular average detecting controlled coefficients

**Lemma.** Fix $`B>0`$. There exists $`h\in\mathbb C[K]`$ such that for every regular function $`f`$ with

$$
 f(1)\ne0,\qquad
 \Vert f\Vert_\infty\le 2|f(1)|,\qquad
 \Vert z_i f\Vert_\infty\le 2B|f(1)|\quad\text{for all }i
$$

on the compact real form, one has $`m(hf)\ne0`$, where $`m`$ denotes the probability Haar integral.

**Proof.** Use the short paths of length at most $`\delta/B`$ to bound the oscillation at the identity by $`2\delta|f(1)|`$. Apply the uniform approximation lemma with $`P(f)=2|f(1)|`$ and error $`1/4`$. The resulting $`h`$ satisfies $`|m(hf)-f(1)|\le |f(1)|/2`$. $`\square`$
