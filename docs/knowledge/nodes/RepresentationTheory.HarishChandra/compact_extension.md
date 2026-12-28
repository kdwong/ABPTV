---
id: harish_chandra.compact_extension
title: The algebraic infinitesimal action on compact sections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_bilinear
- harish_chandra.bracket_evaluation
- harish_chandra.first_derivative
- harish_chandra.compact_realization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactExtension
  declarations:
  - Langlands.HarishChandra.CompactInduction.existsUnique_action
  - Langlands.HarishChandra.CompactInduction.parabolic_evaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The algebraic infinitesimal action on compact sections

**Theorem.** Let $`C`$ be the compact induction of $`(E,\tau)`$ from
$`i\colon H\to K`$, with right action $`\rho`$ and evaluation $`q`$.
Let $`(\mathfrak g,K)`$ be a Harish-Chandra pair and let
$`j\colon\mathfrak p\to\mathfrak g`$ be a Lie homomorphism with
$`\mathfrak g=j\mathfrak p+\mathfrak k`$. Let $`d`$ be a representation of
$`\mathfrak p`$ on $`E`$. Assume the two compatibility conditions of
[[node:harish_chandra.first_derivative|the first derivative lemmas]],
namely agreement on the intersection after evaluation and covariance
of $`d`$ under $`H`$. There is a unique Lie action $`L`$ making $`C`$ a
$`(\mathfrak g,K)`$-module and satisfying $`q L(jU)=d(U)q`$ for all
$`U\in\mathfrak p`$. Evaluation is then a morphism for the parabolic pair.

**Proof.** Let $`D`$ be the first derivative of these lemmas.
The [[node:harish_chandra.compact_bilinear|bilinear lifting theorem]]
applied to the adjoint representation and $`C`$ gives a $`K`$-equivariant
linear map $`L\colon\mathfrak g\to\mathrm{End}(C)`$ with
$`qL(A)v=D(A)v`$. Its restriction to $`\mathfrak p`$ has the prescribed
evaluation. For $`Z\in\mathfrak k`$,

$$
 q\rho(k)L(Z)v=D(\mathrm{Ad}(k)Z)\rho(k)v
             =q\rho(k)d\rho(Z)v.
$$

Compact translates of $`q`$ separate vectors, so $`L(Z)=d\rho(Z)`$.
The [[node:harish_chandra.bracket_evaluation|bracket criterion]] now
gives the Lie algebra relation. Conversely the required evaluation
rule and the compact differential prescribe $`qL(A)`$ by the sum
decomposition. Compact covariance then determines $`q\rho(k)L(A)`$
for every $`k`$, hence determines $`L(A)`$. Equivariance of $`q`$ for $`H`$
and $`\mathfrak p`$ gives equivariance for the parabolic pair. $`\square`$
