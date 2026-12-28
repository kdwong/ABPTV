---
id: harish_chandra.first_derivative
title: Evaluation of the infinitesimal action at the identity
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.FirstDerivative
  declarations:
  - Langlands.HarishChandra.first_derivative
  - Langlands.HarishChandra.first_derivative_covariant
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Evaluation of the infinitesimal action at the identity

**Lemma.** Let $`(\mathfrak g,K)`$ be a Harish-Chandra pair,
$`\kappa\colon\mathfrak k\to\mathfrak g`$ the inclusion,
$`j\colon\mathfrak p\to\mathfrak g`$ a Lie homomorphism, and assume
$`\mathfrak g=j\mathfrak p+\kappa\mathfrak k`$. Let $`(V,\rho)`$ be
a rational $`K`$-module and $`(E,d)`$ a $`\mathfrak p`$-module.
Suppose $`q\colon V\to E`$ is linear and
$`d(U)q=q\thinspace d\rho(Z)`$ whenever $`jU=\kappa Z`$. There is a unique linear
map $`D\colon\mathfrak g\to\mathrm{Hom}(V,E)`$ satisfying

$$
 D(jU+\kappa Z)(v)=d(U)q(v)+q(d\rho(Z)v).
$$

**Proof.** The prescribed linear map on $`\mathfrak p\oplus\mathfrak k`$
vanishes on the kernel of $`(U,Z)\mapsto jU+\kappa Z`$ by the intersection
condition. This map onto $`\mathfrak g`$ is surjective, so the displayed
formula gives a well-defined linear map and determines it uniquely.
$`\square`$

**Lemma.** Suppose $`i\colon H\to K`$, that $`q`$ intertwines $`H`$ with
an action $`\tau`$ on $`E`$, and that for each $`h\in H`$ and $`U\in\mathfrak p`$
there exists $`U'`$ satisfying $`jU'=\mathrm{Ad}(i(h))jU`$ and
$`d(U')\tau(h)=\tau(h)d(U)`$. Then

$$
 D(\mathrm{Ad}(i(h))A)(\rho(i(h))v)=\tau(h)D(A)v.
$$

**Proof.** Write $`A=jU+\kappa Z`$ as above. Use the hypothesis for the
first summand, conjugation equivariance of the compact differential
for the second, and equivariance of $`q`$ for both. $`\square`$
