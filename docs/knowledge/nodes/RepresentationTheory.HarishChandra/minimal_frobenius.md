---
id: harish_chandra.minimal_frobenius
title: Maps into a minimal principal series from ordinary equations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_levi
- harish_chandra.compact_frobenius
- harish_chandra.levi_coinvariants
- harish_chandra.compact_defect
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.MinimalFrobenius
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.minimal_frobenius
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Maps into a minimal principal series from ordinary equations

Let $`P_0=M_0A_0N_0`$ be a minimal parabolic and $`T`$ a representation of $`M_0`$ extended trivially across $`A_0`$. Assume that the normalizing half trace $`\rho_0`$ vanishes on the nilradical.

**Theorem.** Let $`p:V\to T`$ be a nonzero $`M_0`$-map annihilating $`\mathfrak n_0 V`$ and satisfying $`pH=(\nu+\rho_0)(H)p`$ for all split $`H`$. There exists a nonzero $`(\mathfrak g,K)`$-map from $`V`$ into the compact realization of $`I_{P_0}(T,\nu)`$ with evaluation $`p`$.

**Proof.** Differentiation gives the intertwining identity for $`\mathfrak m_0`$. It holds for the split summand by hypothesis. Both sides vanish on the nilradical. The assertion follows by Frobenius reciprocity in the compact realization. $`\square`$
