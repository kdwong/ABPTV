---
id: harish_chandra.word_generators
title: Finite generators for the joint action
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_category
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.WordGenerators
  declarations:
  - Langlands.HarishChandra.word_generators
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generators for the joint action

**Lemma.** Let $`V`$ be a $`(\mathfrak g,K)`$-module which is finitely generated over $`U(\mathfrak g)`$. Every $`v\in V`$ belongs to a finite set $`F`$ for which the vectors $`w u`$, $`u\in F`$, $`w`$ a word in $`K`$ and $`\mathfrak g`$, span $`V`$ over $`\mathbb C`$.

**Proof.** Adjoin $`v`$ to a finite set of generators over $`U(\mathfrak g)`$. The indicated complex span contains these generators and is stable under $`\mathfrak g`$, hence under the whole enveloping algebra. $`\square`$
