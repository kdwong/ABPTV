---
id: harish_chandra.refined_ordinary
title: Preserving simultaneous ordinary weights in a Cartan refinement
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_refinement
- harish_chandra.cartan_forms
- harish_chandra.finite_coinvariants
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RefinedOrdinary
  declarations:
  - Langlands.HarishChandra.Jacquet.IsCartanRefinement.refine_ordinary
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Preserving simultaneous ordinary weights in a Cartan refinement

**Proposition.** In a Cartan refinement let $`V`$ be finitely generated over $`U(\mathfrak u)`$ and let $`L`$ be stable under the Cartan and the positive algebra. Suppose there is a nonzero form vanishing on $`L+\mathfrak u V`$ and having prescribed weights for a subfamily of the split directions. Then there is a nonzero Cartan eigenform with those same weights which vanishes on $`L+j\mathfrak n^+ V`$.

**Proof.** The subspace of forms satisfying the given vanishing and eigenvalue equations is finite dimensional, since it lies in $`(V/\mathfrak u V)^*`$. The normalization and bracket conditions in the definition of a Cartan refinement imply that all the Cartan and positive transposes preserve this subspace. The extremal Cartan form lemma now applies. $`\square`$
