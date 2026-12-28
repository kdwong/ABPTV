---
id: harish_chandra.graded_compact_sum
title: The compact sum and intersection criterion for a graded parabolic
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_retraction
- harish_chandra.parabolic_splitting
- harish_chandra.positive_brackets
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedCompactSum
  declarations:
  - Langlands.HarishChandra.Parabolic.graded_compact_sum
---

# The compact sum and intersection criterion for a graded parabolic

**Proposition.** Let $`e:(\mathfrak m,C)\hookrightarrow (\mathfrak g,K)`$ be a closed embedding of pairs. Fix
$`a\in\mathfrak z(\mathfrak m)^C`$. Write $`\mathfrak n`$ for the
sum of the positive real eigenspaces of $`\mathrm{ad}(ea)`$.
Suppose that

$$
\mathfrak g=e(\mathfrak m)+\mathfrak n+\mathfrak k,\qquad
(e(\mathfrak m)+\mathfrak n)\cap\mathfrak k=e(\mathrm{Lie}C).
$$

There is a parabolic splitting with inclusion of
$`e(\mathfrak m)+\mathfrak n`$ whose projection takes $`X`$ to
$`Y`$ precisely when $`X-eY\in\mathfrak n`$.

**Proof.** The positive retraction theorem gives the subalgebra
and its projection. Inclusion of $`e(\mathfrak m)`$ gives the
section. Since $`C`$ fixes $`a`$, the compact action preserves the
positive eigenspaces. It follows from the graph description that
the projection is equivariant. The assumed sum and intersection
are the two compact conditions for a splitting. $`\square`$
