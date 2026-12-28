---
id: harish_chandra.compact_tests
title: Separation by finite-dimensional compact test spaces
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dual_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactTests
  declarations:
  - Langlands.HarishChandra.Osborne.compact_tests
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Separation by finite-dimensional compact test spaces

**Lemma.** Let $`V`$ be an algebraic $`(\mathfrak g,K)`$-module
with reductive compact group. For every $`v\ne0`$ there is a
finite-dimensional $`R\subset V^*`$ with $`R\mathfrak k\subseteq R`$
and $`f(v)\ne0`$ for some $`f\in R`$.

**Proof.** Choose $`f`$ in the restricted dual separating $`v`$
from zero. The finite-dimensional compact submodule containing
$`f`$ is stable under the differentiated compact action. Indeed
its matrix coefficients with values in the quotient are zero,
so their derivatives are zero. On the restricted dual the Lie
action is negative transpose. $`\square`$
