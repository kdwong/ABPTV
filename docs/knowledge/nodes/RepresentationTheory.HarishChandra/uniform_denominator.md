---
id: harish_chandra.uniform_denominator
title: A common neighbourhood for vanishing of derivative-stable families
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.identity_cotangent
- harish_chandra.tangent_ideal
- harish_chandra.euler_derivation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.UniformDenominator
  declarations:
  - Langlands.HarishChandra.Orbit.intersection_denominator
  - Langlands.HarishChandra.Orbit.uniform_denominator
  - Langlands.HarishChandra.Orbit.identity_neighbourhood
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A common neighbourhood for vanishing of derivative-stable families

**Proposition.** Let $`A`$ be a Noetherian complex algebra, $`u:A\to\mathbb C`$ a character, $`\mathfrak m=\ker u`$, and $`D_i`$ a finite family of derivations whose values span the tangent space at $`u`$. There exists $`t\in A`$ with $`u(t)=1`$ such that $`ta=0`$ for every $`a`$ in every subset $`S\subseteq\mathfrak m`$ stable under all $`D_i`$. In particular, one such $`t`$ works for all subsets of $`\mathcal O(K)`$ consisting of functions vanishing at $`1`$ and stable under all left-invariant derivatives.

**Proof.** Put $`N=\bigcap_n\mathfrak m^n`$. By Artin–Rees, $`N=\mathfrak m N`$. The determinant form of Nakayama's lemma gives $`t\equiv1`$ modulo $`\mathfrak m`$ with $`tN=0`$. Choose $`b_i\in\mathfrak m`$ so that $`T=\sum_i b_iD_i`$ induces the identity on $`\mathfrak m/\mathfrak m^2`$. If $`S\subseteq\mathfrak m^n`$ then $`T(S)\subseteq\mathfrak m^{n+1}`$ by derivative stability. The Euler formula on degree $`n`$ gives $`nS\subseteq\mathfrak m^{n+1}`$. Induction from $`n=1`$ proves $`S\subseteq N`$. For an affine group the coordinate ring is Noetherian and the values of a basis of the invariant derivations span the tangent space at $`1`$. $`\square`$
