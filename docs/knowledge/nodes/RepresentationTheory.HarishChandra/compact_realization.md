---
id: harish_chandra.compact_realization
title: Comparison with the compact realization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_restriction
- harish_chandra.pair_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRealization
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactSection
  - Langlands.HarishChandra.Parabolic.compact_section
  - Langlands.HarishChandra.Parabolic.bijective_of_compact
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Comparison with the compact realization

**Definition.** Let $`i\colon H\to K`$ be the compact Levi inclusion.
An algebraic compact section is a map $`F\colon K\to E`$ with
$`F(i(h)k)=\tau(h)F(k)`$, with values spanning a finite-dimensional
subspace of $`E`$, such that $`k\mapsto\lambda(F(k))`$ is regular for each
$`\lambda\in E^*`$.

**Lemma.** If $`V`$ is an algebraic $`(\mathfrak g,K)`$-module and
$`a\colon V\to E`$ is an $`H`$-map then $`k\mapsto a(kv)`$ is an algebraic
compact section for every $`v\in V`$.

**Proof.** The formula for left multiplication follows from equivariance.
The image under $`a`$ of the finite-dimensional compact span of $`v`$
contains all values. Each coefficient is a matrix coefficient of $`V`$.
$`\square`$

**Theorem.** Assume $`\mathfrak g=\mathfrak p+\mathfrak k`$. Suppose the map
$`a`$ above also intertwines $`\mathfrak p`$ with the normalized inducing
action. If the compact translates of $`a`$ separate $`V`$ and every algebraic
compact section has the form $`k\mapsto a(kv)`$, the Frobenius lift
$`T\colon V\to I_P(E,\nu)`$ is an isomorphism.

**Proof.** Its compact translates have evaluations $`a(kv)`$, proving
injectivity. For $`w\in I_P(E,\nu)`$ apply the lemma to evaluation at the
identity. Find $`v`$ with $`a(kv)=(kw)(1)`$ for every $`k`$. Then $`Tv-w`$
has zero evaluations on $`K`$. By
[[node:harish_chandra.compact_restriction|compact separation]], $`Tv=w`$.
$`\square`$
