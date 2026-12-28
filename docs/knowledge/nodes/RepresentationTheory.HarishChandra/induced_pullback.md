---
id: harish_chandra.induced_pullback
title: Injectivity of pullback for an induced morphism
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.induced_cokernel
- harish_chandra.jacquet_pullback
- harish_chandra.weight_filtration
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducedPullback
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.induced_pullback
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Injectivity of pullback for an induced morphism

**Proposition.** Consider an exact sequence $`X\xrightarrow{f}Y\xrightarrow{q}Z\to0`$ of algebraic Levi modules. Let $`I`$ denote normalized induction for a split parabolic pair with invariant character vanishing on the compact Levi algebra. Fix the nilradical operators, grading and transpose weight $`\chi`$ in the ambient pair. If the torsion dual of $`I(Z)`$ has a [[node:harish_chandra.weight_filtration|weight filtration]] beginning at zero with subsequent real parts below $`-\mathrm{Re}\chi`$, then pullback along $`I(f)`$ is injective on the ordinary eigenforms at $`\chi`$.

**Proof.** By [[node:harish_chandra.induced_cokernel|exactness]], $`I(q)`$ is onto with kernel equal to the image of $`I(f)`$. The assumed bound excludes ordinary eigenforms on $`I(Z)`$. Apply [[node:harish_chandra.jacquet_pullback|the pullback proposition]]. $`\square`$
