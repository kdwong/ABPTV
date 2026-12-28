---
id: harish_chandra.resolvent_separation
title: Separation of evaluation from the transpose images
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.resolvent_forms
- harish_chandra.resolvent_dense
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventSeparation
  declarations:
  - Langlands.HarishChandra.Jacquet.resolvent_separation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Separation of evaluation from the transpose images

**Proposition.** Suppose $`P,A`$ satisfy the hypotheses of the density theorem, and $`q`$ is a nonzero $`P`$-bounded linear form satisfying $`qA=0`$. Suppose a space $`W\subset V^*`$ contains, for every $`\varepsilon>0`$, a form $`f`$ with $`|q-f|\le\varepsilon P`$. Then some $`f\in W`$ fails the uniform estimate defining the subspace above.

**Proof.** Otherwise choose such an $`f`$ and take $`t`$ large enough that its constant $`D`$ satisfies $`D/t\le\varepsilon`$. By accretivity and $`qA=0`$,

$$
 |q(v+tAv)|=|q(v)|\le\varepsilon P(v)+D P(v+tAv)/t\le2\varepsilon P(v+tAv).
$$

The density theorem gives the same estimate on all of $`V`$. Letting $`\varepsilon`$ tend to zero contradicts nonvanishing. $`\square`$
