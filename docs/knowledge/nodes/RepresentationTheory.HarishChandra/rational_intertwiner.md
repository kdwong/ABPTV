---
id: harish_chandra.rational_intertwiner
title: Ratios of intertwining coefficients on admissible compact modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_projection
- harish_chandra.compressed_schur
- harish_chandra.rational_commutant
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RationalIntertwiner
  declarations:
  - Langlands.HarishChandra.rational_intertwiner
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ratios of intertwining coefficients on admissible compact modules

**Theorem.** Fix a reductive group $`K`$ and complex $`K`$-modules
$`V,W`$ with $`V`$ rational and admissible, and fix a $`K`$-isomorphism
$`e\colon V\to W`$. Let $`\pi_z,\sigma_z`$ be representations of a monoid
$`D`$ on these spaces, with matrix coefficients in a complex subalgebra
$`R`$ of the functions on a set $`\Omega`$. Suppose $`\pi_{z_0}`$ is
irreducible and $`e`$ intertwines $`\pi_{z_0}`$ with $`\sigma_{z_0}`$. For a
subset $`S`$ of $`\Omega`$, let $`T_z\colon V\to W`$ be $`K`$-maps intertwining
$`\pi_z`$ with $`\sigma_z`$ for $`z\in S`$. For any $`u,v\in V`$, $`f,g\in W^*`$
with $`f(eu)\ne0`$, there are $`p,q\in R`$ with $`p(z_0)\ne0`$ and

$$
          p(z)g(T_z v)=q(z) f(T_z u)\qquad(z\in S).
$$

**Proof.** Identify $`W`$ with $`V`$ via $`e`$. Choose a
[[node:harish_chandra.finite_projection|finite sum of isotypic components]]
$`U`$ containing $`u,v`$, with inclusion $`j`$ and retraction $`r`$. Each
$`e^{-1}T_z`$ commutes with $`jr`$. Consequently $`r e^{-1}T_z j`$
intertwines $`r\pi_z(d)j`$ and $`r e^{-1}\sigma_z(d)e j`$. At $`z_0`$ these
two operators coincide for every $`d`$. Their common commutant consists
of scalars by [[node:harish_chandra.compressed_schur|Schur's lemma on a
finite dimensional subspace]]. Apply the
[[node:harish_chandra.rational_commutant|finite dimensional assertion]]
and use that the projection fixes $`u,v`$. $`\square`$

No continuity in $`z`$ of the given operators is required. If $`T_{z_0}=e`$
and $`R`$ consists of polynomials, the displayed identity represents the
ratio by a rational function wherever the denominators are nonzero.
