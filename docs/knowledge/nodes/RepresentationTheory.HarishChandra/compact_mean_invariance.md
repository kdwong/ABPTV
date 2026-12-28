---
id: harish_chandra.compact_mean_invariance
title: Translation invariance and infinitesimal invariance of the compact mean
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_real_restriction
- harish_chandra.invariant_coefficient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactMeanInvariance
  declarations:
  - Langlands.HarishChandra.Jacquet.compactMean_left
  - Langlands.HarishChandra.Jacquet.compactMean_derivative
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Translation invariance and infinitesimal invariance of the compact mean

**Theorem.** Let $`L`$ be a compact real form with Zariski dense image in $`K`$, and let $`m`$ be the mean of scalar regular functions for a bi-invariant finite measure on $`L`$. Then $`m(f(g\thinspace\cdot))=m(f)`$ for every $`g\in K`$. For each left-invariant derivation $`D`$ on $`\mathbb C[K]`$ one has $`m(Df)=0`$.

**Proof.** By the comultiplication the functions $`g\mapsto m(f(g\thinspace\cdot))`$ and $`g\mapsto m(f(\cdot\thinspace g))`$ are regular. They are constant on $`L`$ by invariance, hence on $`K`$ by Zariski density. Differentiate the second one at the identity. Applying the tangent to the second tensor factor of the comultiplication of $`f`$ gives $`Df`$, so the derivative is $`m(Df)`$. $`\square`$
