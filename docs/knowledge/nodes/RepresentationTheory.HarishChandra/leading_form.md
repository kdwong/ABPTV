---
id: harish_chandra.leading_form
title: The opposite parabolic map attached to a leading form
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.weak_integral
- harish_chandra.parabolic_covariance
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.LeadingForm
  declarations:
  - Langlands.HarishChandra.Parabolic.leading_represented
  - Langlands.HarishChandra.Parabolic.leading_functional
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The opposite parabolic map attached to a leading form

**Lemma.** Let $`V`$ be a pair module, $`H`$ a reductive compact Levi with algebraic inclusion, and $`E`$ an admissible rational $`H`$-module. Let $`e:V^\vee\to E^*`$ be $`H`$-equivariant and $`L`$ an $`H`$-invariant bilinear form on $`V\times V^\vee`$ vanishing on $`V\times\ker e`$. For every $`v\in V`$ there is an $`x\in E`$ with $`(ef)(x)=L(v,f)`$ for all $`f`$.

**Proof.** Apply [[node:harish_chandra.weak_integral|representability]] to the map $`E\to(V^\vee)^*`$ transposed from $`e`$ and to $`v\mapsto L(v,\cdot)`$. $`\square`$

**Theorem.** Let $`V`$ be a pair module and $`E`$ an irreducible admissible module for the Levi pair. Let $`\bar P`$ be the opposite parabolic with compact Levi $`H`$, Lie algebra $`\bar{\mathfrak p}`$ and normalized inducing action $`D`$. Suppose that $`e:V^\vee\to E^*`$ intertwines the dual compact Levi and infinitesimal Levi actions. Suppose that a nonzero bilinear form $`L:V\times V^\vee\to\mathbb C`$ is invariant under the compact and infinitesimal Levi, vanishes on $`V\times\ker e`$, and satisfies $`L(\bar{\mathfrak n}V,V^\vee)=0`$. Here the opposite radical is spanned by negative weight vectors, and the compact Levi inclusion is algebraic.

There is a unique opposite parabolic morphism $`\beta:V\to E`$ satisfying

$$
(e f)(\beta v)=L(v,f)\qquad(v\in V,\space f\in V^\vee).
$$

This morphism is nonzero.

**Proof.** Regard $`e`$ by transposition as a compact morphism $`E\to(V^\vee)^*`$. The [[node:harish_chandra.weak_integral|representability lemma]] applies to this map and the compact map $`v\mapsto L(v,\cdot)`$, since $`L`$ vanishes on $`\ker e`$ in its second argument. For every $`v`$ it gives $`u_v\in E`$ representing this functional. The common annihilator of $`e(V^\vee)`$ is a proper Levi submodule of $`E`$, hence zero. Thus $`u_v`$ is unique and depends linearly on $`v`$. Testing against all $`ef`$ proves equivariance for the two Levi actions and vanishing on the opposite radical. These imply the required parabolic covariance. Nonvanishing follows from $`L\ne0`$. $`\square`$
