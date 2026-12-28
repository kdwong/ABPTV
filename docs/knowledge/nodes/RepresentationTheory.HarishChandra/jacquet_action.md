---
id: harish_chandra.jacquet_action
title: Action on the nilradical completion
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_completion
- harish_chandra.jacquet_lifting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetAction
  declarations:
  - Langlands.HarishChandra.Jacquet.Acts
  - Langlands.HarishChandra.Jacquet.Acts.unique
  - Langlands.HarishChandra.Jacquet.Acts.zero
  - Langlands.HarishChandra.Jacquet.Acts.add
  - Langlands.HarishChandra.Jacquet.Acts.smul
  - Langlands.HarishChandra.Jacquet.project_action
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Action on the nilradical completion

**Definition.** For $`T\in\mathrm{End}\thinspace V`$ and $`x,y\in\widehat V`$ write $`\widehat T x=y`$ if, for every $`n`$, there is an $`m`$ such that $`Tv`$ represents $`y_n`$ whenever $`v`$ represents $`x_m`$. This is the action of the continuous extension in the filtration topology.

**Lemma.** The value $`y`$ is unique if it exists, and this relation is linear in the pair $`(x,y)`$. Suppose $`T`$ preserves each $`\mathcal N^n V`$ and commutes with $`A`$. Then the projection $`P`$ defined by the polynomial representatives satisfies $`\widehat T P v=P(Tv)`$ for every $`v`$.

**Proof.** Representatives at larger levels are representatives at smaller levels. Taking the maximum of two indices therefore proves uniqueness. At each fixed output level the condition at a single input class implies $`T\mathcal N^m V\subset\mathcal N^n V`$ by subtraction. Use representatives at a common level and linearity to obtain the assertions for sums and scalar multiples. For the last assertion use $`T p_n(A)=p_n(A)T`$ at level $`n`$. $`\square`$
