---
id: harish_chandra.factor_sections
title: Polynomial sections obtained from affine factors
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.affine_factors
- harish_chandra.vector_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.FactorSections
  declarations:
  - Langlands.HarishChandra.Jacquet.factor_sections
  - Langlands.HarishChandra.Jacquet.factors_nonzero
  - Langlands.HarishChandra.Jacquet.uncountable_choice
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Polynomial sections obtained from affine factors

**Lemma.** Suppose $`B(z)`$ is affine and $`L`$ is a finite list of indices. Then the function $`z\mapsto P_L(z,B(z))v`$ is a vector polynomial for every $`v`$. If $`x\ne a_i`$ for all $`i`$, then $`P_L(0,x)\ne0`$. Moreover, if one can choose such a list from a countable index set at each member of an uncountable set of parameters, some list occurs at uncountably many parameters.

**Proof.** Each affine factor preserves polynomial sections. Induction on the length gives polynomial dependence and nonvanishing at the specified argument. A countable set has only countably many finite lists. A countable union of countable sets is countable, which gives the last assertion. $`\square`$
