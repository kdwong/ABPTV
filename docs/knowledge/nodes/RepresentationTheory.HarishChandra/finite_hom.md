---
id: harish_chandra.finite_hom
title: Finiteness of Hom and the central action on a Harish-Chandra module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_multiplicity
- harish_chandra.word_generators
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.FiniteHom
  declarations:
  - Langlands.HarishChandra.finite_hom
  - Langlands.HarishChandra.endomorphism_polynomial
  - Langlands.HarishChandra.central_polynomial
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finiteness of Hom and the central action on a Harish-Chandra module

**Theorem.** Let $`V`$ be a rational $`(\mathfrak g,K)`$-module finitely
generated over $`U(\mathfrak g)`$, and let $`W`$ be an admissible
$`(\mathfrak g,K)`$-module. Then
$`\mathrm{Hom}_{\mathfrak g,K}(V,W)`$ is finite-dimensional.

**Proof.** Fix finitely many generators $`v_1,\ldots,v_s`$. For each
$`i`$ the vectors $`T v_i`$ as $`T`$ runs over all compact intertwiners
lie in a single finite-dimensional subspace $`W_i`$ by
[[node:harish_chandra.finite_multiplicity|admissibility]].
Simultaneous evaluation on these generators embeds the stated
space into $`\bigoplus_i W_i`$. $`\square`$

**Corollary.** Every endomorphism of a Harish-Chandra module satisfies
a nonzero polynomial. In particular this holds for the action of every
central element of $`\mathfrak g`$ fixed by $`K`$.

**Proof.** Evaluation of polynomials at an endomorphism is a linear map
from the infinite-dimensional polynomial algebra into a finite-dimensional
endomorphism space and is therefore not injective. A fixed central
element commutes with both actions. $`\square`$
