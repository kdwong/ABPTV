---
id: harish_chandra.jet_order
title: The filtration by the order of derivatives
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.symbol_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetOrder
  declarations:
  - Langlands.HarishChandra.Jet.order
  - Langlands.HarishChandra.Jet.order_mono
  - Langlands.HarishChandra.Jet.mem_order
  - Langlands.HarishChandra.Jet.apply_mem
  - Langlands.HarishChandra.Jet.order_le
  - Langlands.HarishChandra.Jet.scalar_on_order
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The filtration by the order of derivatives

Let $`q\in U`$ and $`S_X\in\mathrm{End}_{\mathbb C}(U)`$ for
$`X`$ in a set $`L`$. Put $`J_0=0`$ and $`J_{m+1}=\mathbb C q+\sum_X S_XJ_m`$.

**Lemma.** The filtration is increasing. Let $`R`$ be a subspace
of operators $`A`$ with $`Aq\in\mathbb C q`$, stable under taking
commutators with each $`S_X`$. If $`A\in R`$ and $`Aq=cq`$, then
$`(A-c)J_{m+1}\subset J_m`$ for every $`m\ge0`$.

**Proof.** The inclusion $`J_m\subset J_{m+1}`$ follows by induction.
For the assertion on $`A`$, the difference kills $`q`$. On $`S_X u`$
it is $`S_X(A-c)u+[A,S_X]u`$. For $`u\in J_m`$ the first summand is
in $`J_m`$ by induction, as is the second by the same assertion for
the commutator. At $`m=0`$ one has $`u=0`$. $`\square`$
