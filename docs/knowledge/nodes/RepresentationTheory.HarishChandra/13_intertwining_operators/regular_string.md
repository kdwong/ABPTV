---
id: unitary_shimura.regular_string
title: Products of separately normalized regular factors
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.parabolic_blocks
- harish_chandra.standard_system
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RegularString
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.regular_string
  - Langlands.RealCoveringGroups.StandardIntegral.regular_string_image
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Products of separately normalized regular factors

**Theorem.** Let $`D(R,Q)`$ be a normalized standard system at the
point $`x`$, and let $`Q_0,\ldots,Q_n`$ be an increasing sequence
of chambers. For each step let $`B(Q_{i+1},Q_i)`$ be a nonzero
regular specialization of an intertwining family in the same
direction. Then the product

$$
 T=B(Q_n,Q_{n-1})\cdots B(Q_1,Q_0)
$$

is nonzero. It is a unique nonzero scalar multiple of $`D(Q_n,Q_0)`$,
and has the same kernel and image.

**Proof.** By uniqueness of the regular line each factor is a nonzero
scalar multiple of its normalized value. Induction using the product
law shows that the product of these scalars multiplies $`D(Q_n,Q_0)`$.
This value is nonzero, so the multiplier is unique. Multiplication by
a nonzero scalar changes neither kernel nor image. $`\square`$
