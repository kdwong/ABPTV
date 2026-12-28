---
id: harish_chandra.refined_eigenform
title: Refinement of an ordinary exponent without changing its split weight
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.extreme_eigenvector
- harish_chandra.triangular_refinement
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.RefinedEigenform
  declarations:
  - Langlands.HarishChandra.Osborne.IsRefinement.eigenform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Refinement of an ordinary exponent without changing its split weight

**Proposition.** Assume the refinement conditions for $`(i,H,\Delta,S,j)`$, and let $`V`$ have finite-dimensional ordinary coinvariants by $`i(\mathfrak u)`$. If $`\eta`$ occurs on a nonzero ordinary eigenform for $`H`$, then there exists a nonzero form $`f`$ annihilating $`i(\mathfrak u)V`$ and $`SV`$ such that $`fH=\eta f`$ and $`f\Delta=\chi f`$ for some $`\chi\in\mathbf C`$.

**Proof.** The space of forms of weight $`\eta`$ on the ordinary quotient is finite dimensional. The transpose of $`\Delta`$ preserves it by normalization and commutation with $`H`$. Each transpose of $`X\in S`$ preserves it by normalization and the fact that $`[H,X]\in i(\mathfrak u)`$. Such a transpose decreases the real part of the $`\Delta`$-weight by a strictly positive amount. The preceding lemma gives the assertion. $`\square`$
