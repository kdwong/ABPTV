---
id: harish_chandra.positive_perturbation
title: Perturbation of a grading on a chamber face
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_positive
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PositivePerturbation
  declarations:
  - Langlands.HarishChandra.Jacquet.PositivePerturbation
  - Langlands.HarishChandra.Jacquet.PositivePerturbation.positive
  - Langlands.HarishChandra.Jacquet.PositivePerturbation.stable
  - Langlands.HarishChandra.Jacquet.PositivePerturbation.actions_commute
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Perturbation of a grading on a chamber face

**Definition.** A positive perturbation $`b`$ of $`a`$ on a set $`N`$ of generators commutes with $`a`$. Each $`Y\in N`$ satisfies $`[a,Y]=cY`$ and $`[b,Y]=dY`$ with $`c\ge0`$ and $`d>0`$ real.

**Lemma.** Each $`a+tb`$ for $`t>0`$ grades $`N`$ positively. On every representation the actions of $`a,b`$ commute and preserve the filtration by powers of $`N`$.

**Proof.** The weight is $`c+td>0`$. The representation takes the bracket $`[a,b]=0`$ to the commutator. Commuting either operator past a product of $`n`$ generators leaves a linear combination of products of length $`n`$, together with the term having the operator at the right. $`\square`$
