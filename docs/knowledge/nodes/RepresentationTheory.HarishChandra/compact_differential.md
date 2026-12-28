---
id: harish_chandra.compact_differential
title: Differentiation of the compact action
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferential
  declarations:
  - Langlands.HarishChandra.compactDifferential
  - Langlands.HarishChandra.compactDifferential_spec
  - Langlands.HarishChandra.compactDifferential_conjugate
  - Langlands.HarishChandra.differentiate_covariance
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Differentiation of the compact action

**Definition.** Let $`V`$ be a rational representation $`\rho`$ of the
complex algebraic group $`K`$. For $`Y\in\mathrm{Lie}K`$ write
$`d\rho(Y)`$ for the unique endomorphism satisfying

$$
 \lambda(d\rho(Y)v)=Y_e\big(k\mapsto\lambda(\rho(k)v)\big)
$$

for all $`v\in V`$ and $`\lambda\in V^*`$. Here $`Y_e`$ is evaluation of
the left invariant derivation at the identity. Existence and uniqueness
are given by the [[node:unitary_shimura.harish_chandra_modules|coaction formula]].

**Lemma.** The map $`Y\mapsto d\rho(Y)`$ is linear. If
$`Z=\mathrm{Ad}(k)Y`$, then
$`d\rho(Z)\rho(k)=\rho(k)d\rho(Y)`$.

**Proof.** Linearity follows by applying the corresponding rule for
derivations to each matrix coefficient. For the second identity
differentiate $`x\mapsto\lambda(\rho(kxk^{-1})\rho(k)v)`$ at the
identity in direction $`Y`$. The conjugation formula gives the value
$`\lambda(d\rho(Z)\rho(k)v)`$, whereas cancellation gives
$`\lambda(\rho(k)d\rho(Y)v)`$. Linear functionals separate vectors. $`\square`$

**Proposition.** Let $`(\mathfrak g,K)`$ be a Harish-Chandra pair.
If $`L\colon\mathfrak g\to\mathrm{End}(V)`$ is linear and
$`\rho(k)L(A)v=L(\mathrm{Ad}(k)A)\rho(k)v`$, then

$$
 [d\rho(Y),L(A)]=L([Y,A])
$$

for each $`Y\in\mathrm{Lie}K`$ and $`A\in\mathfrak g`$.

**Proof.** Differentiate the covariance equality after application of
an arbitrary $`\lambda\in V^*`$. The product rule for the bilinear form
$`(A,v)\mapsto\lambda(L(A)v)`$ gives the two terms on the right of
$`d\rho(Y)L(A)v=L([Y,A])v+L(A)d\rho(Y)v`$. $`\square`$
