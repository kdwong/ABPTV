---
id: harish_chandra.algebraic_average
title: Averaging linear functionals by complete reducibility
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
  - LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.AlgebraicAverage
  declarations:
  - Langlands.HarishChandra.vanish_on_invariants
  - Langlands.HarishChandra.existsUnique_average
  - Langlands.HarishChandra.nonzero_trace_comp
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Averaging linear functionals by complete reducibility

**Lemma.** Let $`V`$ be a semisimple representation of a group $`K`$ over
$`\mathbb C`$. An invariant linear functional on $`V`$ which vanishes on
$`V^K`$ is zero.

**Proof.** If the functional is nonzero it is a surjection onto the
trivial representation $`\mathbb C`$. Such a surjection has an equivariant
section, so an invariant vector maps to $`1`$. $`\square`$

**Proposition.** Every linear functional $`q`$ on $`V`$ has a unique
invariant average, defined to be the invariant functional agreeing with
$`q`$ on $`V^K`$.

**Proof.** Compose the restriction of $`q`$ to $`V^K`$ with an equivariant
retraction onto $`V^K`$. Uniqueness follows by applying the lemma to the
difference of two averages. $`\square`$

**Lemma.** Let $`U,E`$ be semisimple representations of a group $`H`$ with
$`U`$ finite-dimensional. If $`a\colon U\to E`$ is a nonzero $`H`$-map, there
is an $`H`$-map $`b\colon E\to U`$ with $`\mathrm{tr}(ba)\ne0`$.

**Proof.** Choose an equivariant projection from $`E`$ to the image of
$`a`$ and a section to $`U`$ of the corestriction of $`a`$. Their composite
$`b`$ satisfies $`aba=a`$. Thus $`ba`$ is a nonzero idempotent. Its trace
is its positive rank. $`\square`$
