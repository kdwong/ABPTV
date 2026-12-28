---
id: harish_chandra.paired_exponents
title: Comparison for duals of all submodules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dual_restriction
- harish_chandra.graded_pairing
- harish_chandra.jacquet_positive
- harish_chandra.opposite_exponents
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PairedExponents
  declarations:
  - Langlands.HarishChandra.Jacquet.OppositeExponents.of_pairing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Comparison for duals of all submodules

**Theorem.** Suppose $`-a`$ and $`a`$ positively grade two generating sets in the Lie algebra of a Harish-Chandra pair. For every submodule $`C`$ assume algebraicity of the gradings on the respective ordinary quotients of $`C`$ and $`C^\vee`$, together with a graded pairing of the completed modules. Then opposite ordinary exponent comparison holds at every $`\chi`$.

**Proof.** The adjoint action has only finitely many distinct weights. An eigenform on $`C`$ vanishing on the first generating set annihilates the corresponding first power. Apply the graded pairing proposition to $`C,C^\vee`$. Pull back the resulting eigenform on $`C^\vee`$ along the surjection $`V^\vee\to C^\vee`$. This preserves nonvanishing, kills the annihilator of $`C`$ and preserves the required eigenform equations. $`\square`$
