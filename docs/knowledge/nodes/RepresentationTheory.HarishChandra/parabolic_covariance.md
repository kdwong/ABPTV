---
id: harish_chandra.parabolic_covariance
title: Covariance on a Levi factor and contracted root spaces
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.ParabolicCovariance
  declarations:
  - Langlands.HarishChandra.Parabolic.separates
  - Langlands.HarishChandra.Parabolic.contracting_action
  - Langlands.HarishChandra.Parabolic.oppositeHom
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Covariance on a Levi factor and contracted root spaces

**Notation.** Write $`\mathfrak q=\mathfrak l\ltimes\mathfrak u`$ for the
opposite parabolic, $`r\colon\mathfrak q\to\mathfrak l`$ for the projection
and $`t`$ for the splitting. Denote its action inflated from the Levi by
$`D(Y)=d(rY)+(\nu(rY)+\rho_{\mathfrak q}(Y))1_E`$, as in
[[node:harish_chandra.normalized_induction|normalized parabolic induction]].
Let $`H\in\mathfrak q`$ and suppose $`\mathfrak u`$ is spanned by those
$`Y\in\ker r`$ satisfying $`[H,Y]=aY`$ for some real $`a<0`$.

**Lemma.** Suppose $`(\tau,d)`$ is irreducible. Let $`e\colon F\to E^*`$
be a nonzero linear map. If its image is stable under the transposes of
$`\tau(k)`$ for $`k\in K_L`$ and $`D(tZ)`$ for $`Z\in\mathfrak l`$, then
$`e(F)`$ separates the points of $`E`$.

**Proof.** The annihilator in $`E`$ is stable under $`\tau`$ and $`D(tZ)`$.
Since $`D(tZ)`$ differs from $`d(Z)`$ by a scalar, the annihilator is a
Levi submodule. It is proper by nonvanishing, hence zero. $`\square`$

**Proposition.** Let $`V`$ have actions $`\pi`$ of $`K`$ and $`d\pi`$ of
$`\mathfrak g`$. Let $`i\colon K_L\to K`$ and $`j\colon\mathfrak q\to\mathfrak g`$
be the inclusions. Suppose $`\beta\colon V\to E`$ is linear,
$`\beta\pi(i k)=\tau(k)\beta`$ and $`\beta d\pi(j t Z)=D(tZ)\beta`$.
If $`\beta d\pi(jY)=0`$ on the indicated negative root vectors, then
$`\beta`$ intertwines the whole parabolic pair.

**Proof.** A negative root vector belongs to the derived algebra since
$`Y=a^{-1}[H,Y]`$. Hence $`\rho_{\mathfrak q}(Y)=0`$ and $`D(Y)=0`$.
The desired identity extends to their span by linearity. Apply the
decomposition $`X=t(rX)+(X-t(rX))`$ for each $`X\in\mathfrak q`$ and
then take products of the two kinds of generators. $`\square`$
