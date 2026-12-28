---
id: harish_chandra.trace_naturality
title: Naturality and duality of traces of matrix powers
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.product_action
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.TraceNaturality
  declarations:
  - Langlands.HarishChandra.Osborne.power_natural
  - Langlands.HarishChandra.Osborne.trace_natural
  - Langlands.HarishChandra.Osborne.power_transpose
  - Langlands.HarishChandra.Osborne.trace_transpose
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Naturality and duality of traces of matrix powers

**Lemma.** Let $`A`$ be a square matrix with entries in $`\mathfrak g`$. Let $`T`$ intertwine the Lie actions $`\sigma`$ and $`\tau`$. Then $`T`$ intertwines the corresponding entries of $`\sigma(A)^n`$ and $`\tau(A)^n`$ and hence the two traces. For the action $`\sigma^*`$ by negative transpose on the full dual, the $`(j,k)`$ entry of $`\sigma^*(-A^t)^n`$ is the transpose of the $`(k,j)`$ entry of $`\sigma(A)^n`$. In particular the trace is the transpose of the trace.

**Proof.** The assertion for a product of matrices follows from the multiplication formula, by moving $`T`$ through each summand. Transposition reverses the order of factors. The two signs cancel at each entry, and summing diagonal entries gives the last assertion. $`\square`$
