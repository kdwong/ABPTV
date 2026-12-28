---
id: harish_chandra.wall_direction
title: A transverse split direction in a wall Levi
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_family
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallDirection
  declarations:
  - Langlands.HarishChandra.Parabolic.WallDirection
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A transverse split direction in a wall Levi

**Definition.** Let $`M\subset L\subset G`$ be the fixed Levi, a wall
Levi and the ambient group, with Lie inclusions $`n,e`$ in that
order. Let $`A:\Omega\to\mathfrak m`$ be the family of split elements
and $`\lambda:\Omega\to\mathbb C`$ a normalized relative root form.
A transverse split direction consists of $`b\in\mathfrak m`$ with
$`d=nb`$ having the following properties.

* One has $`d\in[\mathfrak l,\mathfrak l]`$ and
  $`nA(z)-\lambda(z)d\in\mathfrak z(\mathfrak l)`$ for all $`z`$.
* If $`nX\in[\mathfrak l,\mathfrak l]`$, then
  $`X=Y+Z+cb`$ for $`Y\in[\mathfrak m,\mathfrak m]`$,
  $`Z\in\mathfrak k_M`$ and $`c\in\mathbb C`$.
* The element $`d`$ is Killing orthogonal to $`\mathfrak k_L`$,
  and the two real numbers
  $`p=\kappa_G(ed,ed)`$ and $`q=\kappa_L(d,d)`$ are positive.

In the application $`b`$ grades the inner opposite parabolics.
The second condition expresses relative split rank one.
