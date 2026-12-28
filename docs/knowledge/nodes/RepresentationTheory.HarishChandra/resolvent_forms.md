---
id: harish_chandra.resolvent_forms
title: A subspace of linear forms satisfying a uniform estimate
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graph_seminorm
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventForms
  declarations:
  - Langlands.HarishChandra.Jacquet.resolventForms
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A subspace of linear forms satisfying a uniform estimate

**Definition.** Let $`P`$ be a seminorm on a complex vector space $`V`$. For an endomorphism $`A`$ of $`V`$ take the subspace of $`V^*`$ consisting of the forms $`f`$ satisfying

$$
 t|f(v)|\le D P(v+tAv)\qquad (v\in V,\space t>0)
$$

for some $`D\ge0`$ depending on $`f`$. The triangle inequality and homogeneity show that this is a subspace.
