---
id: harish_chandra.compact_compatibility
title: Compatibility of a normalized twist with the compact Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.normalized_induction
- harish_chandra.compact_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactCompatibility
  declarations:
  - Langlands.HarishChandra.Parabolic.regular_restriction
  - Langlands.HarishChandra.Parabolic.normalized_agreement
  - Langlands.HarishChandra.Parabolic.normalized_covariance
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compatibility of a normalized twist with the compact Levi

**Notation.** Let $`i\colon H\to K`$ be an algebraic group homomorphism
with pullback $`\phi\colon\mathcal O(K)\to\mathcal O(H)`$.
Let $`\kappa_H,\kappa_K`$ be the Lie embeddings of the Levi and ambient
Harish-Chandra pairs. Retain the parabolic inclusion $`j`$ and projection
$`r`$ to the Levi, and put $`c(U)=\nu(rU)+\rho_P(U)`$.

**Lemma.** Pullback along $`i`$ preserves regularity. Let $`q\colon V\to E`$
intertwine the compact actions of $`H`$, with $`V`$ a rational $`K`$-module
and $`E`$ an algebraic Levi module. Suppose for $`U\in\mathfrak p`$ and
$`Z\in\mathfrak k`$ there is $`A\in\mathrm{Lie}H`$ with
$`rU=\kappa_H A`$, $`c(U)=0`$ and
$`A_e(\phi(f))=Z_e(f)`$ for every $`f\in\mathcal O(K)`$. Then
$`d_\nu(U)q=q\thinspace d\rho(Z)`$. In particular the intersection condition
follows if these hypotheses hold whenever $`jU=\kappa_K Z`$.

**Proof.** Composition with $`i`$ is represented by $`\phi`$ on the
coordinate rings. For each $`\lambda\in E^*`$ and $`v\in V`$ the functions
$`h\mapsto\lambda(q(\rho(i(h))v))`$ and $`h\mapsto\lambda(\tau(h)q(v))`$
are equal. Differentiate using the specified tangents. Since $`c(U)=0`$,
the resulting identity is precisely the desired equality tested against
$`\lambda`$. $`\square`$

**Lemma.** Suppose $`U'`$ lies over the conjugate of $`U`$ by $`i(h)`$, with
$`rU'=\mathrm{Ad}(h)rU`$ and $`c(U')=c(U)`$. Then
$`d_\nu(U')\tau(h)=\tau(h)d_\nu(U)`$.

**Proof.** This is covariance of the Levi action and invariance of the
scalar twist. $`\square`$
