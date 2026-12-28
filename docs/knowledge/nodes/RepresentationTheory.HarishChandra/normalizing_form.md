---
id: harish_chandra.normalizing_form
title: Normalization of a finite family of restricted forms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.scaled_bracket
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizingForm
  declarations:
  - Langlands.HarishChandra.Casimir.normalizing_form
  - Langlands.HarishChandra.Casimir.restricted_error
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalization of a finite family of restricted forms

**Lemma.** Let $`(u_m)_{m\in T}`$ be a finite family of vectors in a real normed space, at least one nonzero. Then there exist $`d>0`$ and $`a\in T`$ such that $`\Vert d u_a\Vert=1`$ and $`\Vert d u_m\Vert\le1`$ for all $`m`$.

**Proof.** Choose a vector of largest norm and take the reciprocal of its norm. $`\square`$

**Lemma.** With the above normalization suppose $`v-Yu_a=\sum_m e_m u_m`$ for a linear operator $`Y`$ and $`\sum_m|e_m|\le b`$. If $`t\ge0`$, then $`\Vert t d v-tY(d u_a)\Vert\le tb`$.

**Proof.** The difference is $`t\sum_m e_m(d u_m)`$. Apply the bound for a linear combination of vectors in the unit ball. $`\square`$

In the application $`u_m=q_m J`$ is the restriction of a real form to the least compact eigenspace, $`v=q_a P_i`$, and $`Y`$ is the transpose of the compact generator on that eigenspace.
