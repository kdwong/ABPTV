---
id: unitary_shimura.compact_haar
title: Algebraic averaging and integration on a compact real form
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.algebraic_average
- harish_chandra.compact_bilinear
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactHaar
  declarations:
  - Langlands.RealCoveringGroups.compact_haar_average
  - Langlands.RealCoveringGroups.compact_haar_pairing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic averaging and integration on a compact real form

**Proposition.** Let $`K`$ be complex reductive, let
$`u\colon K_0\to K`$ be a Zariski dense homomorphism from a compact
group such that regular functions restrict to continuous functions,
and take right Haar probability measure $`dk`$ on $`K_0`$. Suppose
$`\rho`$ is a rational $`K`$-representation on $`V`$, $`q\in V^*`$ and
$`l\in(V^*)^K`$ satisfies $`l=q`$ on $`V^K`$. Then

$$
                 l(v)=\int_{K_0}q(\rho(u(k))v)\thinspace dk .
$$

**Proof.** Each integrand is continuous, so the integral gives a
linear functional. It is invariant under $`u(K_0)`$ by right
invariance of Haar measure, hence under $`K`$ by Zariski density
and rationality. On $`V^K`$ the integral is $`q`$ since the total measure
is one. Use the [[node:harish_chandra.algebraic_average|uniqueness
of the algebraic average]]. $`\square`$

**Corollary.** For rational modules $`W,V`$ let $`B,Q`$ be bilinear forms
on $`W\times V`$ such that $`B`$ is invariant and the associated forms
agree on $`(W\otimes V)^K`$. Then

$$
 B(w,v)=\int_{K_0}Q(u(k)w,u(k)v)\thinspace dk .
$$

**Proof.** Apply the proposition to the
[[node:harish_chandra.compact_bilinear|rational tensor product]].
$`\square`$
