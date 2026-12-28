---
id: harish_chandra.projected_hom
title: Lifting an intertwiner of projected actions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.ProjectedHom
  declarations:
  - Langlands.HarishChandra.projected_hom
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Lifting an intertwiner of projected actions

Let $`\pi,\sigma`$ be representations of a monoid $`D`$ on $`V,W`$.
Let $`j:U\to V`$, $`k:U'\to W`$ have left inverses $`p,q`$.
Suppose $`j(U)`$ generates $`V`$ and the translates $`q\sigma(d)`$
separate $`W`$. Any linear map $`X:U\to U'`$ with
$`Xp\pi(d)j=q\sigma(d)kX`$ for every $`d`$ is the restriction
of a morphism $`T:V\to W`$ satisfying $`Tj=kX`$.

**Proof.** Consider the set of $`v`$ for which there is a $`w`$
satisfying $`Xp\pi(d)v=q\sigma(d)w`$ for all $`d`$. This is a
submodule containing $`j(U)`$ and hence is $`V`$. Separation gives
uniqueness of $`w`$. The equations imply linearity and
equivariance of the map $`v\mapsto w`$ and give the required
restriction on $`j(U)`$. $`\square`$
