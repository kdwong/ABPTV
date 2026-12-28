---
id: harish_chandra.graded_graph
title: The graph of the graded Levi projection
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_splitting
- harish_chandra.positive_part
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedGraph
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.IsGradedBy
---

# The graph of the graded Levi projection

**Definition.** Let $`(j,r,t)`$ be a splitting of the parabolic
$`\mathfrak p`$ over the embedding $`e`$ with Levi $`\mathfrak l`$.
The splitting is graded by $`a\in\mathfrak l`$ if, for every
$`X\in\mathfrak g`$ and $`Y\in\mathfrak l`$,

$$
(\exists Z\in\mathfrak p,\space jZ=X,\space rZ=Y)
\quad\Longleftrightarrow\quad
X-e(Y)\in\mathfrak n(e(a)).
$$

Here $`\mathfrak n(e(a))`$ denotes the positive real summand of
the inner grading.
