---
id: harish_chandra.finite_regular_span
title: Finite systems with coefficients in a regular span
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteRegularSpan
  declarations:
  - Langlands.HarishChandra.regularSpan.finite_cover
  - Langlands.HarishChandra.regularSpan.absorb
  - Langlands.HarishChandra.regularSpan.reduction
  - Langlands.HarishChandra.regularSpan.reduction_value
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite systems with coefficients in a regular span

**Lemma.** Write $`R=\mathcal R_T(F)`$ as in
[[node:harish_chandra.regular_span]]. For any linear map $`L:M\to N`$
and subspace $`B`$ of $`N`$, a finite-dimensional subspace $`A\subseteq L(R)+B`$ lies in $`L(W)+B`$ for some finite-dimensional $`W\subseteq F+TW`$. If $`A\subseteq M`$ is finite dimensional and $`A\subseteq R+TA`$,
then $`A\subseteq R`$. If $`F`$ is finite dimensional and $`F\subseteq TR`$,
then each member of $`R`$ lies in a finite-dimensional $`T`$-invariant subspace.

**Proof.** Choose a finite spanning family for $`A`$. For each member
take a representation in $`L(R)+B`$ and a finite-dimensional witness
for the element of $`R`$. Add these witnesses. In the second assertion,
take $`L=1`$ and $`B=TA`$. Then $`A+W\subseteq F+T(A+W)`$.
For the last assertion take $`A=F`$, $`L=T`$, $`B=0`$. Then $`W\subseteq F+TW=TW`$, so $`W=TW`$ by finite dimensionality. For $`x\in R`$ take its witness $`B\subseteq F+TB`$. Then $`x\in W+B\subseteq T(W+B)`$, hence equality again. $`\square`$
