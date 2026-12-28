---
id: harish_chandra.rees_generation
title: Generating the Rees module in degree zero
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.rees_operators
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.ReesGeneration
  declarations:
  - Langlands.HarishChandra.Jacquet.rees_generation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generating the Rees module in degree zero

**Lemma.** Suppose $`\sigma`$ is a representation of the Lie algebra
$`\mathfrak u`$ on $`D`$ and $`S\subset D`$ generates $`D`$ as a
$`\mathfrak u`$-module. Every linear subspace of the sequence space
stable under the [[node:harish_chandra.rees_operators|Rees generators]]
and containing $`S`$ in degree zero contains
$`\mathfrak u^nD`$ in degree $`n`$ for all $`n\ge0`$.
Here the inclusion in degree $`n`$ sends a vector to the sequence with
this coefficient in degree $`n`$ and all other coefficients zero.

**Proof.** The degree-zero subspace is stable under $`\sigma`$ and
contains $`S`$, hence contains $`D`$. Acting by the degree-one generators
on degree $`n`$ and taking linear combinations gives the induction step,
since $`\mathfrak u^{n+1}D`$ is spanned by $`\sigma(X)v`$ for
$`v\in\mathfrak u^nD`$. $`\square`$
