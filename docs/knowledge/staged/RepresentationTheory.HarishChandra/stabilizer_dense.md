---
id: harish_chandra.stabilizer_dense
title: Zariski density of the real compact stabilizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.stabilizer_equation
- harish_chandra.separating_translate
- harish_chandra.invariant_moments
- harish_chandra.invariant_majorant
- harish_chandra.compact_fixing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.StabilizerDense
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.stabilizer_dense
---

# Zariski density of the real compact stabilizer

**Theorem.** Let $`\rho`$ be a rational representation of $`K`$ on
$`V`$ and let $`S\subseteq V`$. Assume there is a conjugate-linear
map fixing each $`\rho(u^{-1})v`$ for $`u`$ in the compact real
form $`U`$ and $`v\in S`$. Every closed affine subgroup of $`K`$
containing the pointwise stabilizer $`T`$ of $`S`$ in $`U`$ contains
the pointwise stabilizer of $`S`$ in $`K`$. In particular $`T`$ is
Zariski dense in the latter stabilizer.

**Proof.** Suppose that a point $`z`$ of the complex stabilizer
does not belong to the given subgroup. Since $`T`$ is compact,
the separation lemma gives a regular function $`f`$ with
$`F(u)=\mathrm{Re}(f(zu)-f(u))>0`$ on $`T`$. At each
$`u\notin T`$ use the equation of a vector of $`S`$ moved by $`u`$.
The invariant majorant lemma gives a $`z`$-invariant regular
function $`P`$, real and nonnegative on $`U`$, vanishing at $`1`$,
with $`F+P`$ strictly positive on $`U`$. This contradicts the
invariant moment identities. The pointwise stabilizer in $`K`$
is closed, by regularity of all matrix coefficients. $`\square`$
