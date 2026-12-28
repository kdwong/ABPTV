---
id: harish_chandra.jet_generation
title: Finite generation on all Taylor quotients
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.lie_generation
- harish_chandra.top_coefficient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetGeneration
  declarations:
  - Langlands.HarishChandra.Jacquet.jet_generation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation on all Taylor quotients

**Proposition.** Let $`\mathfrak u`$ act on $`W`$, let $`T`$ commute with this action and let $`W\to V`$ be an equivariant surjection with kernel $`TW`$. Assume $`V`$ is finitely generated over $`U(\mathfrak u)`$. If $`p:W\to J`$ is a surjective intertwining map vanishing on $`T^mW`$, then $`J`$ is finitely generated.

**Proof.** Lift a finite generating set $`F`$ of $`V`$ to $`W`$. Use the images by $`p`$ of $`T^r F`$ for $`0\le r<m`$. Let $`U`$ be a stable subspace containing these images. We show by descending induction that $`p(T^rW)\subseteq U`$. This holds at $`m`$. If it holds at $`r+1`$, then the inverse image of $`U`$ under $`pT^r`$ contains $`TW`$. Its image in $`V`$ is stable and contains $`F`$, hence is all of $`V`$. The inverse image therefore equals $`W`$. The assertion at $`r=0`$ proves the claim. $`\square`$
