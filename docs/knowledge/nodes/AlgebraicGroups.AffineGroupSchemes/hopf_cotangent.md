---
id: affine_group_schemes.hopf_cotangent
title: Cotangent spaces and étaleness of affine groups
kind: theorem
status: proved
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.affine_etale_differentials
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGeometry.HopfCotangent
  declarations:
  - Langlands.AlgebraicGeometry.hopfCotangentEquiv
  - Langlands.AlgebraicGeometry.hopfCotangentEquiv_D
  - Langlands.AlgebraicGeometry.hopfCotangentEquiv_map
  - Langlands.AlgebraicGeometry.bijective_mapBaseChange_of_hopfAugmentationCotangentMap
  - Langlands.AlgebraicGeometry.hopfDerivationEquivDualCotangent
  - Langlands.AlgebraicGeometry.hopfDerivationEquivDualCotangent_comp
  - Langlands.AlgebraicGeometry.formallyEtale_of_bijective_hopfDerivation_comap
  - Langlands.AlgebraicGeometry.hopfAugmentationIdeal
  - Langlands.AlgebraicGeometry.hopfAugmentationClass
  - Langlands.AlgebraicGeometry.hopfAugmentationCotangentMap
verification:
  alignment: pending
---

# Cotangent spaces and étaleness of affine groups

**Proposition.** Let $`A`$ be a commutative Hopf algebra over a field $`k`$,
with counit $`\epsilon`$ and comultiplication $`\Delta`$. Write
$`I=\ker\epsilon`$, and let $`\pi\colon A\to I/I^2`$ send $`a`$ to the class of
$`a-\epsilon(a)1`$. There is a natural $`A`$-linear isomorphism

$$
\Omega_{A/k}\simeq A\otimes_k I/I^2
$$

under which $`da`$ corresponds to $`(\mathrm{id}_A\otimes\pi)\Delta(a)`$.

**Proof.** For $`G=\mathrm{Spec}\thinspace A`$, the automorphism
$`(g,h)\mapsto(g,gh)`$ of $`G\times_k G`$ identifies $`G\times_k\lbrace1\rbrace`$ with
the diagonal. The diagonal ideal modulo its square is $`\Omega_{A/k}`$.
The ideal of $`G\times_k\lbrace1\rbrace`$ modulo its square is
$`A\otimes_k I/I^2`$ by flatness over $`k`$. Pullback of
$`1\otimes a-a\otimes1`$ is $`\Delta(a)-a\otimes1`$, whose class is
$`(\mathrm{id}_A\otimes\pi)\Delta(a)`$. Every homomorphism of affine
group schemes commutes with these product automorphisms. $`\square`$

**Corollary.** Let $`f\colon A\to B`$ be a morphism of commutative Hopf
algebras over $`k`$. Give $`k`$ its coefficient action via the counit in
each case. If $`B`$ is formally smooth over $`k`$ and precomposition with
$`f`$ gives a bijection
$`\mathrm{Der}_k(B,k)\to\mathrm{Der}_k(A,k)`$, then $`B`$ is
formally étale over $`A`$.

**Proof.** By the proposition and the universal property of differentials,
precomposition on derivations is the $`k`$-linear dual of the induced map
on cotangent spaces at the identities. A map of vector spaces whose dual
is bijective is itself bijective. The proposition then identifies
$`B\otimes_A\Omega_{A/k}\to\Omega_{B/k}`$ with the scalar extension of
this cotangent map. The criterion for formal étaleness from absolute
differentials applies. $`\square`$
