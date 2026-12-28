---
id: harish_chandra.osborne_series
title: The product of the graded quotients and the symbols of the Lie action
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_degree
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneSeries
  declarations:
  - Langlands.HarishChandra.Osborne.series
  - Langlands.HarishChandra.Osborne.denominator
  - Langlands.HarishChandra.Osborne.liftAction
  - Langlands.HarishChandra.Osborne.symbol
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# The product of the graded quotients and the symbols of the Lie action

**Definition.** Let $`F_n`$ and $`R_n`$ be the degree spaces and their denominators. For a family $`B_n`$ let $`\prod_n B_n`$ denote the subspace of sequences $`(v_n)`$ with $`v_n\in B_n`$. Form the quotient

$$
 Q=\left(\prod_{n\ge0}F_n\right)\bigg/\left(\prod_{n\ge0} R_n\right).
$$

The symbol $`s(X)`$ of $`X\in\mathfrak g`$ on $`Q`$ is induced by the linear operator

$$
 (v_n)_{n\ge0}\longmapsto (0,\sigma(X)v_0,\sigma(X)v_1,\ldots).
$$

The inclusions $`\mathfrak gF_n\subseteq F_{n+1}`$ and $`\mathfrak gR_n\subseteq R_{n+1}`$ imply that the operator on the quotient is defined. The map $`X\mapsto s(X)`$ is complex linear.
