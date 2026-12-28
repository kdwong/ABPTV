---
id: harish_chandra.integral_squares
title: Squares of integral frequencies
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.integral_directions
- harish_chandra.differentiated_coefficient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.IntegralSquares
  declarations:
  - Langlands.HarishChandra.Casimir.IsIntegralDirection.square_frequency
  - Langlands.HarishChandra.Casimir.IsIntegralDirection.square_coefficient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Squares of integral frequencies

**Lemma.** Suppose $`Y`$ is an integral compact direction, $`\rho`$ a rational representation and $`T=d\rho(Y)`$. If $`0\ne v`$ and $`T^2 v=-r v`$ for $`r\ge 0`$, then $`\sqrt r`$ is an integer.

**Proof.** Take a coefficient $`a(k)=f(\rho(k)v)`$ with $`f(v)\ne0`$. Differentiating twice gives $`Y^2 a=-r a`$. Write $`s=\sqrt r`$. Then $`Ya+\sqrt{-1}s a`$ is an eigenfunction of eigenvalue $`\sqrt{-1}s`$ if nonzero. If it vanishes, $`a`$ is an eigenfunction of eigenvalue $`-\sqrt{-1}s`$. In either case integrality gives the result. $`\square`$
