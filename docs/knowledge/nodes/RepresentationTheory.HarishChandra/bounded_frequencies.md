---
id: harish_chandra.bounded_frequencies
title: Finite sets of possible integral frequencies
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.integral_squares
- harish_chandra.direction_bound
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.BoundedFrequencies
  declarations:
  - Langlands.HarishChandra.Casimir.finite_squares
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite sets of possible integral frequencies

**Lemma.** For each $`B\in\mathbb R`$, there is a finite list $`L`$ of real numbers containing every $`r\ge0`$ such that $`\sqrt r`$ is an integer at most $`B`$.

**Proof.** Choose a natural number $`N>B`$. The list of squares of the integers $`0,\ldots,N-1`$ has the required property. $`\square`$
