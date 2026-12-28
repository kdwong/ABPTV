---
id: harish_chandra.regular_refinement
title: A regular semisimple refinement of the split grading
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.triangular_refinement
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.RegularRefinement
  declarations:
  - Langlands.HarishChandra.Osborne.IsRegularRefinement
  - Langlands.HarishChandra.Osborne.IsRegularRefinement.le_derived
  - Langlands.HarishChandra.Osborne.IsRegularRefinement.orthogonal
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A regular semisimple refinement of the split grading

**Definition.** A refinement $`(i,H,\Delta,S,j)`$ is called regular if $`L=j(\mathfrak n^-)+\mathrm{span}(S)`$ contains $`[\Delta,\mathfrak g]`$, the centralizer $`\mathfrak t`$ of $`\Delta`$ is abelian and each element of $`\mathfrak t`$ acts semisimply by the adjoint action.

**Lemma.** One has $`L\subseteq[\mathfrak g,\mathfrak g]`$. If $`\mathfrak g`$ is finite dimensional reductive, the Killing orthogonal of $`L`$ is contained in $`\mathfrak t`$.

**Proof.** Eigenvectors for $`\mathrm{ad}\Delta`$ with nonzero eigenvalue are brackets. For $`X\perp L`$, invariance of the Killing form gives $`\kappa(Y,[X,\Delta])=\kappa([\Delta,Y],X)=0`$ for all $`Y`$. The bracket belongs to the derived ideal, where the Killing form detects zero. $`\square`$
