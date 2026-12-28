---
id: harish_chandra.resolvent_control
title: Estimates for the transpose of the grading and the radical
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.resolvent_forms
- harish_chandra.graph_accretive
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventForms
  declarations:
  - Langlands.HarishChandra.Jacquet.grading_control
  - Langlands.HarishChandra.Jacquet.radical_control
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Estimates for the transpose of the grading and the radical

**Lemma.** Let $`p,A,B_i,\alpha_i`$ satisfy the hypotheses of the graph seminorm lemma and let $`P`$ be the resulting graph seminorm. If $`|g|\le Cp`$ with $`C\ge0`$, then $`gA`$ and all $`gB_i`$ with $`\alpha_i>0`$ belong to the subspace of forms satisfying the uniform estimate.

**Proof.** Since $`tAv=(v+tAv)-v`$, accretivity gives $`t|g(Av)|\le 2CP(v+tAv)`$. For the second assertion use $`t\alpha_i p(B_iv)\le P(v+tAv)`$ and divide by $`\alpha_i`$. $`\square`$
