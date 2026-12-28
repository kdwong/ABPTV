---
id: harish_chandra.refined_polynomial
title: Annihilators for vectors killed by positive directions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.triangular_refinement
- harish_chandra.osborne_trace
- harish_chandra.triangular_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.RefinedPolynomial
  declarations:
  - Langlands.HarishChandra.Osborne.IsRefinement.polynomial
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Annihilators for vectors killed by positive directions

**Proposition.** Let $`\mathfrak g`$ be finite dimensional and let $`(i,H,\Delta,S,j)`$ satisfy the refinement conditions. Write $`L=j(\mathfrak n^-)+\mathrm{span}(S)`$. Let $`A`$ be a square matrix over $`\mathfrak g`$ with off-diagonal entries in $`L`$ and diagonal entries commuting with $`\Delta`$ and spanning $`\mathfrak g`$ modulo $`L`$. Let $`\sigma`$ be a representation of $`\mathfrak g`$, $`v`$ killed by $`S`$, and $`D`$ an endomorphism with $`Dv=0`$ and $`[D,\sigma(X)]=\sigma([\Delta,X])`$ for all $`X`$. Assume that $`\mathrm{tr}(\sigma(A)^d)v\in\mathbf Cv`$ for every $`d>0`$. Then some nonzero $`p\in\mathbf C[t]`$ satisfies $`p(\sigma(H))v=0`$.

**Proof.** Take $`W=\mathbf Cv`$. The trace criterion gives a vanishing degree for $`W`$ relative to $`j`$. The span hypothesis decomposes $`\mathfrak g`$ into stabilizers of $`W`$, elements of strictly negative degree and elements of degree zero. Finally $`\sigma(H)`$ commutes with $`D`$. The polynomial lemma in degree zero applies. $`\square`$
