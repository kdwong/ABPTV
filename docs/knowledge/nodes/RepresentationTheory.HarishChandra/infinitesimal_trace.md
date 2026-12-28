---
id: harish_chandra.infinitesimal_trace
title: Infinitesimal covariance and the action of trace operators
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.scalar_conjugation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalTrace
  declarations:
  - Langlands.HarishChandra.Osborne.trace_commute
  - Langlands.HarishChandra.Osborne.lie_trace
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Infinitesimal covariance and the action of trace operators

**Lemma.** Let $`R`$ be an associative unital complex algebra, $`M`$ a square matrix over $`R`$, $`a\in R`$, and $`U`$ a scalar matrix in the sense of a matrix with entries in $`\mathbf C`$. Suppose $`aI+U`$ commutes with $`M`$. Then $`a`$ commutes with $`\mathrm{tr}(M^n)`$ for all $`n\geq0`$.

**Proof.** Take traces in $`(aI+U)M^n=M^n(aI+U)`$. The terms involving $`U`$ agree because its entries are central. $`\square`$

**Proposition.** Let $`A`$ be a square matrix over $`\mathfrak g`$. Suppose that for every $`X\in\mathfrak g`$ there is a complex matrix $`U`$ with $`[X,A]=AU-UA`$, the bracket on the left being taken entry by entry. Then $`\mathrm{tr}(\sigma(A)^n)`$ commutes with $`\sigma(X)`$ for every Lie representation $`\sigma`$, every $`X`$ and every $`n\geq0`$.

**Proof.** Applying $`\sigma`$ to the covariance equation gives precisely the commutation hypothesis for $`a=\sigma(X)`$ and $`M=\sigma(A)`$. $`\square`$
