---
id: harish_chandra.opposite_graph
title: The graph for an opposite pair
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graded_graph
- harish_chandra.graded_nilradical
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedGraph
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.isGradedBy
  - Langlands.HarishChandra.Parabolic.Splitting.IsGradedBy.projection
---

# The graph for an opposite pair

**Proposition.** For opposite parabolics of grading $`a`$ the first
splitting is graded by $`a`$ and the second by $`-a`$. In any splitting
graded by $`a`$ the equality

$$
rZ=Y\quad\Longleftrightarrow\quad
jZ-e(Y)\in\mathfrak n(e(a))
$$

holds for all $`Z,Y`$.

**Proof.** The positive homogeneous directions of the first
parabolic are real eigenvectors of positive weight. Their span
equals the embedded kernel of the Levi projection, which contains
every positive real eigenspace by the spectral theorem for opposite
parabolics. Subtract the Levi component to obtain the graph equality.
Apply the same argument to the reversed pair. The final equivalence
uses injectivity of the parabolic inclusion. $`\square`$
