---
id: harish_chandra.triangular_refinement
title: A triangular decomposition refining a minimal grading
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.iwasawa_grading
- harish_chandra.triangular_degrees
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.TriangularRefinement
  declarations:
  - Langlands.HarishChandra.Osborne.IsRefinement
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A triangular decomposition refining a minimal grading

**Definition.** Let $`i\colon\mathfrak u\to\mathfrak g`$ and $`j\colon\mathfrak n^-\to\mathfrak g`$ be Lie homomorphisms. Fix $`H,\Delta\in\mathfrak g`$ and $`S\subset\mathfrak g`$. The refinement conditions are as follows.

1. $`[H,\Delta]=0`$ and $`\Delta`$ normalizes $`i(\mathfrak u)`$.
2. For $`X\in S`$, the vector $`X`$ normalizes $`i(\mathfrak u)`$, $`[H,X]\in i(\mathfrak u)`$, and $`[\Delta,X]=cX`$ for some $`c`$ with $`\mathrm{Re}c>0`$.
3. The image of $`j`$ is contained in the sum of the eigenspaces for $`\mathrm{ad}\Delta`$ of eigenvalues with strictly negative real part.

When using these conditions for the trace criterion we separately require that the entries on the diagonal of the chosen matrix centralize $`\Delta`$ and span $`\mathfrak g`$ modulo $`j(\mathfrak n^-)+\mathrm{span}(S)`$.
