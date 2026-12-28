---
id: harish_chandra.tangent_ideal
title: Tangent vectors and stable ideals
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.euler_derivation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.TangentIdeal
  declarations:
  - Langlands.HarishChandra.Orbit.tangent_coefficients
  - Langlands.HarishChandra.Orbit.tangent_ideal
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Tangent vectors and stable ideals

**Proposition.** Let $`A`$ be a Noetherian complex algebra, $`u`$ a
complex point and $`\mathfrak m=\ker u`$. Suppose the derivations
$`D_1,\ldots,D_d`$ span the tangent space at $`u`$. This means that
$`f\in\mathfrak m`$ and $`u(D_i f)=0`$ for all $`i`$ imply
$`f\in\mathfrak m^2`$. If an ideal $`I\subset\mathfrak m`$ is stable
under all $`D_i`$, then $`I`$ is contained in every minimal prime
below $`\mathfrak m`$.

**Proof.** The linear map $`f\mapsto (u(D_i f))_i`$ on
$`\mathfrak m`$ admits a right inverse on its image. Extend the
inverse linearly to $`\mathbb C^d`$, and let $`b_i\in\mathfrak m`$
be the images of the coordinate vectors. Then
$`f-\sum b_i u(D_i f)`$ belongs to $`\mathfrak m^2`$. Replacing
$`u(D_i f)`$ by $`D_i f`$ preserves this congruence. Consequently
$`T=\sum b_i D_i`$ induces the identity on the cotangent space
and sends $`I`$ into $`\mathfrak m I`$. The assertion follows from
the lemma on the Euler derivation. $`\square`$
