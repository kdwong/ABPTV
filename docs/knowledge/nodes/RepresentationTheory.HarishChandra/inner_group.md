---
id: harish_chandra.inner_group
title: Inner automorphisms of a complex semisimple Lie algebra
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.enveloping_exp
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.InnerGroup
  declarations:
  - Langlands.HarishChandra.innerGroup
---

# Inner automorphisms of a complex semisimple Lie algebra

**Definition.** For a complex semisimple Lie algebra
$\mathfrak s$, let $\operatorname{Int}(\mathfrak s)$ be
the subgroup of $\operatorname{GL}(\mathfrak s)$ generated
by the exponentials $\exp(\operatorname{ad}X)$ with
$\operatorname{ad}X$ nilpotent. The exponential is the finite
sum $\sum_{0\le n<m}(\operatorname{ad}X)^n/n!$, where
$(\operatorname{ad}X)^m=0$. This description by generators
makes sense for any complex Lie algebra. We use the term
inner group in the semisimple case.
