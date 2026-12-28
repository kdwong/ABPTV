---
id: harish_chandra.relative_levi_parabolics
title: The outer and inner parabolics of a relative Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_levi_face
- harish_chandra.relative_levi_group
- harish_chandra.restrict_cartan
- harish_chandra.exist_graded_opposite
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviParabolics
  declarations:
  - Langlands.HarishChandra.Parabolic.RelativeLevi.involution
  - Langlands.HarishChandra.Parabolic.RelativeLevi.outer
  - Langlands.HarishChandra.Parabolic.RelativeLevi.inner
---

# The outer and inner parabolics of a relative Levi

**Theorem.** In the setting of the two centralizers for a
relative Levi let $`J`$ take values in the fixed centre of the
original Levi. Suppose $`\theta`$ is an involution of
$`\mathfrak g`$ with fixed algebra $`\mathfrak k`$ reversing all
$`D(v)`$. Its restriction to $`\mathfrak l`$ is an involution
with fixed algebra $`\mathrm{Lie}H`$ reversing all $`nJ(v)`$.
There is a splitting over $`j`$ graded by $`nJ(z)`$. Suppose
$`\gamma_r(o)\gamma_r(u)\ne0`$ and opposite parabolics of degree
$`J(o)`$ over $`e_0`$ are given. Then there are opposite splittings
over $`n`$ graded by $`J(u)`$ and $`-J(u)`$.

**Proof.** Restrict $`\theta`$ to the centralizer of $`D(z)`$.
The element $`nJ(z)`$ is central and fixed by $`H`$. The real
eigenspace decomposition and compact intersection give the
outer splitting. In the larger Levi the relative weights lie
on one line, so the same real eigenspace hypothesis holds.
The centralizer of $`nJ(u)`$ and the inner compact intersection
are the ones computed in the preceding propositions. Apply
the construction of opposite graded parabolics in this Levi.
$`\square`$
