---
id: harish_chandra.joint_shifts
title: Shifts from simultaneous torsion weights to ordinary weights
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.joint_quotient_weight
- harish_chandra.jacquet_power
- harish_chandra.finite_coinvariants
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JointShifts
  declarations:
  - Langlands.HarishChandra.Jacquet.joint_shifts
  - Langlands.HarishChandra.Jacquet.ordinary_of_relative_joint
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Shifts from simultaneous torsion weights to ordinary weights

**Proposition.** Let $`A_y`$ be commuting operators preserving $`U\subseteq V`$ and normalizing the action of a finite-dimensional nilpotent Lie algebra $`\mathfrak u`$ on $`V`$. Suppose $`V`$ is finitely generated over $`U(\mathfrak u)`$ and $`U`$ is invariant under $`\mathfrak u`$. Suppose the operators of $`\mathfrak u`$ are spanned by $`T_i`$ satisfying $`[A_y,T_i]=\alpha_i(y)T_i`$. Every simultaneous weight $`\lambda`$ on $`(U/\mathfrak u U)^*`$ is a sum $`\mu+\alpha_{i_1}+\cdots+\alpha_{i_m}`$ where $`\mu`$ occurs on $`(V/\mathfrak u V)^*`$.

**Proof.** By Artin–Rees the form on $`U`$ kills $`U\cap\mathfrak u^d V`$ for some $`d`$. The preceding lemma supplies a common eigenform of weight $`\lambda`$ on $`V/\mathfrak u^d V`$. Unless this form already annihilates $`\mathfrak u V`$, precompose it with a $`T_i`$ for which the result is nonzero. The commutator identity subtracts $`\alpha_i`$ from the weight. The resulting form annihilates $`\mathfrak u^{d-1} V`$. Induction on $`d`$ proves the assertion. $`\square`$
