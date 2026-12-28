---
id: harish_chandra.symbol_differential
title: The first derivative of a centered multiplier
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_symbols
- harish_chandra.symbol_algebra
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.SymbolDifferential
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.symbol_differential
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The first derivative of a centered multiplier

Write $`D_X=\sigma_0(X)`$ and $`L_Y`$ for the centered linear term
in the common compact realization. Let $`q`$ be evaluation.

**Lemma.** For every $`X,Y\in\mathfrak g`$ there exists $`c`$ such
that $`q D_X L_Y=cq`$.

**Proof.** Write $`X=X_{\mathfrak p}+Z`$ with $`Z\in\mathfrak k`$.
Since $`q L_Y=0`$, the parabolic summand gives zero. The compact
differential is independent of the parameter, so

$$
 [D_Z,L_Y]=\sigma_1([Z,Y])-\sigma_0([Z,Y])
          =L_{[Z,Y]}+\eta([Z,Y])\mathrm{id}.
$$

Evaluate at $`1`$ and use that every centered multiplier has value
zero there. The desired scalar is $`\eta([Z,Y])`$. $`\square`$
