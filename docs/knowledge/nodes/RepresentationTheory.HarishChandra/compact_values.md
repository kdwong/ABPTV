---
id: harish_chandra.compact_values
title: Compact values of normalized algebraic induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_restriction
- harish_chandra.induction_compact_equiv
- harish_chandra.compact_compatibility
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactValues
  declarations:
  - Langlands.HarishChandra.Parabolic.compact_evaluation
  - Langlands.HarishChandra.Parabolic.compact_evaluation_lie
  - Langlands.HarishChandra.Parabolic.compact_evaluation_separates
  - Langlands.HarishChandra.Parabolic.compact_values
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact values of normalized algebraic induction

**Theorem.** Consider a parabolic inclusion $`j\colon\mathfrak p\to\mathfrak g`$
with $`\mathfrak g=j\mathfrak p+\mathfrak k`$, Levi projection $`r`$,
algebraic compact inclusion $`i\colon H\to K`$ with pullback $`\phi`$,
and an algebraic Levi module $`E`$. Write $`c(A)=\nu(rA)+\rho_P(A)`$.
Assume the following two conditions.

1. If $`jA=\kappa_K Z`$, there exists $`Y\in\mathrm{Lie}H`$ with
$`rA=\kappa_H Y`$, $`c(A)=0`$, and $`Y_e\phi=Z_e`$ on regular functions.
2. For $`h\in H`$ and $`A\in\mathfrak p`$, there is $`A'\in\mathfrak p`$ with
$`jA'=\mathrm{Ad}(i(h))jA`$, $`rA'=\mathrm{Ad}(h)rA`$ and
$`c(A')=c(A)`$.

Evaluation $`p`$ on $`I_P(E,\nu)`$ at $`1`$ intertwines both the compact
Levi and the parabolic Lie algebra actions. Its compact translates
separate $`I_P(E,\nu)`$ and give every regular compact section.

**Proof.** Compact and infinitesimal equivariance are the two generator
identities for parabolic evaluation. Separation follows from
$`\mathfrak g=j\mathfrak p+\mathfrak k`$ by the
[[node:harish_chandra.compact_restriction|restriction theorem]].
The two assumptions imply agreement and covariance by the
[[node:harish_chandra.compact_compatibility|compatibility lemma]].
The [[node:harish_chandra.induction_compact_equiv|algebraic identification]]
therefore gives all compact sections. $`\square`$
