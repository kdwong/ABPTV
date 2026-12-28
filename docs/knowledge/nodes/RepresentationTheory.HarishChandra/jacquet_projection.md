---
id: harish_chandra.jacquet_projection
title: Uniqueness of the extremal lift
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_lifting
- harish_chandra.jacquet_bounds
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetProjection
  declarations:
  - Langlands.HarishChandra.Jacquet.normalized_polynomials
  - Langlands.HarishChandra.Jacquet.recover
  - Langlands.HarishChandra.Jacquet.unique_weight
  - Langlands.HarishChandra.Jacquet.project_unique
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniqueness of the extremal lift

**Proposition.** Retain the hypotheses of [[node:harish_chandra.jacquet_bounds|propagation through the filtration]]. Suppose $`\mathcal N V\subset\ker q`$. Then the polynomials $`p_n`$ may be chosen to satisfy $`p_n(\chi)=1`$. With this choice the map $`P`$ of [[node:harish_chandra.jacquet_lifting|polynomial projection]] has the following property. For each $`v\in V`$, $`P v`$ is the unique element $`z\in\widehat V_\chi`$ whose component in $`V/\mathcal N V`$ has image $`qv`$ under the map induced by $`q`$. Thus $`\widehat V_\chi`$ is naturally identified with $`qV`$.

**Proof.** Divide $`p_n`$ by $`p_n(\chi)`$. The class of $`p_1(A)v`$ maps to $`qv`$. If $`z`$ has the required property, let $`w`$ represent its $`n`$-th component for $`n\ge1`$. Compatibility gives $`qw=qv`$. The residue formula for the polynomial $`p_n`$ gives

$$
w\equiv p_n(A)w\equiv p_n(A)v\pmod{\mathcal N^nV}.
$$

The component at $`n=0`$ is necessarily zero. Equality of all components proves the assertion. $`\square`$
