---
id: harish_chandra.moment_vanishing
title: Vanishing of the moments of a finite space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_translates
- harish_chandra.grading_moment
- harish_chandra.filtration_absorption
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.MomentVanishing
  declarations:
  - Langlands.HarishChandra.Osborne.moment_vanishing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Vanishing of the moments of a finite space

**Proposition.** Let $`L\subseteq F\subseteq V`$ and $`R\subseteq V^*`$
with $`F,R`$ finite dimensional. Fix $`A\in\mathrm{End}(V)`$
and a family $`\mathcal B`$ of endomorphisms such that
$`F\subseteq\sum_{B\in\mathcal B}BL`$. Suppose for each
$`B\in\mathcal B`$ there are $`C\in\mathrm{End}(V)`$ and
$`n\in\mathbb Z_{>0}`$ with

$$
 [A,B]=nB,\quad [A,C]=-nC,\quad CL\subseteq F,\quad R(B+C)\subseteq R.
$$

Then $`R(F)=0`$.

**Proof.** Let $`S`$ be the finite-dimensional span of all
$`m(f,v)`$ for $`f\in R`$, $`v\in F`$. For $`v\in L`$ the
moment identities give

$$
 m(f,Bv)=T^n m(f(B+C),v)-T^{2n}m(f,Cv).
$$

The two moments on the right before translation belong to $`S`$.
It follows that $`S\subseteq\sum_{n\ge1}T^n S`$. The positive
translation lemma gives $`S=0`$. Apply each moment to $`1`$. $`\square`$
