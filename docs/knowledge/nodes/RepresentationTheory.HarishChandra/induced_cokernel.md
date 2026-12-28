---
id: harish_chandra.induced_cokernel
title: Exact sequences ending in a quotient of inducing modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.induction_exact
- harish_chandra.induced_morphisms
- harish_chandra.jacquet_evaluation
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducedCokernel
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.induced_surjective
  - Langlands.HarishChandra.Parabolic.Splitting.induced_cokernel
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Exact sequences ending in a quotient of inducing modules

**Proposition.** Let $`R`$ be a split parabolic pair, and let $`\eta`$ be a Lie algebra character of its Levi algebra, invariant under the compact Levi group and zero on its Lie algebra. Write $`I_R`$ for normalized induction with this twist. Suppose $`X\xrightarrow{f}Y\xrightarrow{q}Z\to0`$ is exact in algebraic Levi modules. Then

$$
 I_R(X)\xrightarrow{I_R(f)} I_R(Y)\xrightarrow{I_R(q)} I_R(Z)\longrightarrow0
$$

is exact. The first map need not be injective.

**Proof.** The defining identities of the splitting and the half trace give the hypotheses of [[node:harish_chandra.induction_exact|surjectivity of normalized induction]]. Factor $`f`$ through $`J=\mathrm{im}f`$. Induction carries $`X\to J`$ and $`q`$ to surjections and carries $`J\to Y\to Z`$ to a sequence exact at $`I_R(Y)`$. Functoriality now gives the asserted exactness. $`\square`$
