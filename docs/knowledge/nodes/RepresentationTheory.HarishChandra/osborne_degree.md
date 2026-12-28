---
id: harish_chandra.osborne_degree
title: Multiplication on the successive degree quotients
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_filtration
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneDegree
  declarations:
  - Langlands.HarishChandra.Osborne.filtration_mono
  - Langlands.HarishChandra.Osborne.filtration_le
  - Langlands.HarishChandra.Osborne.act_mem
  - Langlands.HarishChandra.Osborne.lower_le
  - Langlands.HarishChandra.Osborne.previous
  - Langlands.HarishChandra.Osborne.nil_mem
  - Langlands.HarishChandra.Osborne.act_lower
  - Langlands.HarishChandra.Osborne.kill_lower
  - Langlands.HarishChandra.Osborne.filtration_finite
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Multiplication on the successive degree quotients

**Lemma.** In the degree filtration $`F_n`$ with lower spaces $`R_n`$ one has $`F_n\subseteq R_{n+1}\subseteq F_{n+1}`$ and $`\mathfrak g R_n\subseteq R_{n+1}`$. If $`\mathfrak g`$ and $`W`$ are finite dimensional, each $`F_n`$ is finite dimensional. For $`Z\in\mathfrak g`$ with $`ZW\subset W`$, one has $`ZF_n\subseteq F_n`$ for all $`n`$.

**Proof.** The inclusions between consecutive degrees follow from the definitions. For $`X\in\mathfrak g`$ and $`Y\in\mathfrak u`$, write $`Xi(Y)=i(Y)X+[X,i(Y)]`$. Both terms take $`F_n`$ into $`R_{n+2}`$. For stability under $`Z`$, use $`ZX=XZ+[Z,X]`$ and induction. Finite dimensionality follows by induction, taking the sum of the images under a finite basis of $`\mathfrak g`$ at each step. $`\square`$
