---
id: harish_chandra.unimodular
title: Unimodularity of reductive Lie algebras
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.Unimodular
  declarations:
  - Langlands.HarishChandra.trace_ad_zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Unimodularity of reductive Lie algebras

**Lemma.** Let $\mathfrak g$ be a finite dimensional complex Lie
algebra whose solvable radical is its centre. For every
$X\in\mathfrak g$ one has $\operatorname{tr}(\operatorname{ad}X)=0$.

**Proof.** Write $B$ for the Killing form. Its radical is contained
in the solvable radical by Cartan's criterion and is consequently
central. The linear form $c(X)=\operatorname{tr}(\operatorname{ad}X)$
vanishes on the radical of $B$, hence $c(X)=B(X,A)$ for some
$A\in\mathfrak g$, by finite dimensional duality. Invariance of $B$
and the vanishing of $c$ on brackets give
$$
       B(Y,[X,A])=B([Y,X],A)=c([Y,X])=0 .
$$
Thus $[X,A]$ is central for all $X$. Hence
$\operatorname{ad}X\operatorname{ad}A=0$ for every $X$, so
$c(X)=B(X,A)=0$. $\square$
