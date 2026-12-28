---
id: harish_chandra.refined_coordinates
title: The diagonal adjoint coordinates for a regular refinement
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_refinement
- harish_chandra.derived_coordinates
- harish_chandra.osborne_diagonal
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.RefinedCoordinates
  declarations:
  - Langlands.HarishChandra.Osborne.IsRegularRefinement.coordinates
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The diagonal adjoint coordinates for a regular refinement

**Proposition.** Let $`L=j(\mathfrak n^-)+\mathrm{span}(S)`$ for a regular refinement and let $`\mathfrak z`$ be the centre of the reductive algebra $`\mathfrak g`$. Choose an eigenbasis for the adjoint action of the centralizer of $`\Delta`$. There exists a covariant matrix $`A`$ with off-diagonal entries in $`L`$ whose diagonal entries commute with $`\Delta`$ and span $`\mathfrak g`$ modulo $`L+\mathfrak z`$.

**Proof.** Use the adjoint coordinate matrix in the derived ideal. The Killing orthogonal of $`L+\mathfrak z`$ centralizes $`\Delta`$ and acts diagonally. The diagonal span lemma puts the off-diagonal entries in $`L+\mathfrak z`$ and proves the spanning assertion. Since these entries and $`L`$ lie in the derived ideal, their central summands vanish. Finally, the diagonal of $`[\mathrm{ad}X,\mathrm{ad}\Delta]`$ is zero. By invariance and separation on the derived ideal, $`[\Delta,A_{ii}]=0`$. $`\square`$
