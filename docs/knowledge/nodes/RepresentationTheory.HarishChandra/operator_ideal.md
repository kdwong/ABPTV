---
id: harish_chandra.operator_ideal
title: Local units on a simple subquotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.joint_chains
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.OperatorIdeal
  declarations:
  - Langlands.HarishChandra.IsOperatorIdeal
  - Langlands.HarishChandra.IsOperatorIdeal.step
  - Langlands.HarishChandra.IsOperatorIdeal.common
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Local units on a simple subquotient

**Definition.** Let $`\pi`$ represent a monoid on $`V`$. Suppose a linear subspace $`I\subseteq\mathrm{End}(V)`$ is closed under multiplication and under left and right multiplication by the operators $`\pi(m)`$, and every element of $`I`$ preserves each subrepresentation. A local unit on a subspace is an element of $`I`$ acting identically on it.

**Lemma.** Suppose $`B\subset C`$ are subrepresentations and $`C/B`$ is simple. If every vector of $`B`$ is fixed by some element of $`I`$, and one vector $`w\in C\setminus B`$ is fixed by some element of $`I`$, then every vector of $`C`$ is fixed by some element of $`I`$. If each vector of $`V`$ is fixed by some element of $`I`$, then every finite-dimensional subspace of $`V`$ has a local unit.

**Proof.** For $`v\in C\setminus B`$, the subspace $`\lbrace x\in C:Ix\subset B\rbrace`$ is invariant, contains $`B`$ and omits $`w`$, hence equals $`B`$. Thus $`Iv`$ is an invariant subspace of $`C`$ not contained in $`B`$. Write $`v=b+Tv`$ for $`b\in B`$ and $`T\in I`$. Choose $`S\in I`$ fixing $`b`$. Then $`T+S-ST`$ fixes $`v`$. To extend a local unit $`T`$ to one additional vector $`v`$, choose $`S\in I`$ fixing $`v-Tv`$. The same expression still acts identically wherever $`T`$ did and fixes $`v`$ as well. Apply induction on a finite spanning set. $`\square`$
