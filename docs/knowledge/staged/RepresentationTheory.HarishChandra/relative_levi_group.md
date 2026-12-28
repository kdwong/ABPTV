---
id: harish_chandra.relative_levi_group
title: Compact intersections and the transverse stabilizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_levi
- harish_chandra.regular_parabolic
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviGroup
  declarations:
  - Langlands.HarishChandra.Parabolic.RelativeLevi.kernel
  - Langlands.HarishChandra.Parabolic.RelativeLevi.inner_compact
  - Langlands.HarishChandra.Parabolic.RelativeLevi.stabilizer
---

# Compact intersections and the transverse stabilizer

**Proposition.** Let $`(\mathfrak l,H)`$ be a Levi pair of the
wall $`\ker f`$. Then $`n(J(\ker f))`$ is central in $`\mathfrak l`$.
If a splitting over $`e_0`$ exists, then the image
of $`\mathrm{Lie}C`$ in $`\mathfrak l`$ is the full compact
intersection of $`n(\mathfrak m)`$.

Suppose $`f(o)=f(u)`$ and every element of $`K`$ fixing $`e_0(J(o))`$
lies in the image of $`C`$. Then each element of $`H`$ fixing
$`n(J(u))`$ lies in the image of $`C`$ in $`H`$.

**Proof.** The first assertion is the centralizer property.
For the compact intersection,
apply the intersection property for $`e_0`$ and use injectivity of
the differential of $`j`$. Finally $`n(J(o)-J(u))`$ is fixed since $`o-u\in\ker f`$. An element fixing $`n(J(u))`$ then fixes $`n(J(o))`$.
Apply the ambient stabilizer hypothesis and injectivity of $`j`$
on the compact group. $`\square`$
