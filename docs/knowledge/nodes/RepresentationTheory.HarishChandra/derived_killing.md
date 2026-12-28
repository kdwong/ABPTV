---
id: harish_chandra.derived_killing
title: Killing representatives in the derived ideal
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.killing_coordinates
- harish_chandra.osborne_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling
  declarations:
  - Langlands.HarishChandra.Osborne.derived_separation
  - Langlands.HarishChandra.Osborne.derived_functional
  - Langlands.HarishChandra.Osborne.derived_compact
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Killing representatives in the derived ideal

**Lemma.** For a finite-dimensional reductive complex Lie algebra $`\mathfrak g`$, an element of $`\mathfrak g'=[\mathfrak g,\mathfrak g]`$ annihilated by the Killing form is zero. Every linear functional $`f`$ on $`\mathrm{End}(\mathfrak g)`$ has a representative $`Y\in\mathfrak g'`$ such that $`f(\mathrm{ad}X)=\kappa(X,Y)`$. The compact action preserves $`\mathfrak g'`$.

**Proof.** The kernel of $`\kappa`$ is the centre, which has zero intersection with the derived ideal. Decompose a Killing representative of the adjoint functional as a central element plus a derived element. The central summand pairs to zero. Finally the compact action preserves brackets. $`\square`$
