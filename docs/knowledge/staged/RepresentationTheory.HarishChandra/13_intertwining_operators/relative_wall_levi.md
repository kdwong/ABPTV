---
id: unitary_shimura.relative_wall_levi
title: An oriented wall crossing from the larger centralizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.relative_levi_inverse
- harish_chandra.relative_levi_parabolics
- harish_chandra.graded_nontrivial
- unitary_shimura.real_wall_direction
- unitary_shimura.fixed_complex_wall
- harish_chandra.wall_levi
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeWallLevi
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.relative_wall_levi
  - Langlands.RealCoveringGroups.StandardIntegral.relative_wall_levi_image
---

# An oriented wall crossing from the larger centralizer

**Theorem.** Let $`D=e_0J`$ have relative weights on the lines of
$`(\gamma_i)`$ with $`J`$ taking values in the compact-fixed centre
of the initial Levi. Suppose that $`J(o)`$ grades a pair of opposite
parabolics and has the prescribed compact stabilizer. Assume the
ambient involution fixes precisely the compact algebra and reverses
$`D`$. Let $`x,y`$ belong to adjacent chambers separated by $`\gamma_r`$,
oriented so that $`\gamma_r(x)>0>\gamma_r(y)`$. Let $`z`$ be on their
common open face. Suppose splittings of gradings $`J(x),J(y)`$
are given.

Assume a Levi pair of the wall, an occurring weight on the line of
$`\gamma_r`$, a vector $`u`$ with $`\gamma_r(o)=\gamma_r(u)=1`$ and
$`nJ(u)\in[\mathfrak l,\mathfrak l]`$, and the decomposition
$`\mathfrak m=[\mathfrak m,\mathfrak m]+\mathrm{Lie}C+ J_{\mathbb C}(V_{\mathbb C})`$. Then the two splittings admit the
wall Levi, inverse images and transverse direction required for
one-wall induction, with complex parameter form $`(\gamma_r)_{\mathbb C}`$.
The larger compact group has precisely the originally given image in $`K`$.

**Proof.** Construct the outer splitting of degree $`nJ(z)`$ and
the inner opposite splittings of degrees $`\pm J(u)`$. Apply the
inverse-image theorem first at $`x,u`$ and then at $`y,-u`$. The
occurring line shows that the inner grading is noncentral, hence
the inner positive radical is nonzero. The real wall theorem
now gives the transverse direction, its two positive squared
lengths and the rank assertion. The compact stabilizer follows from the group properties of the larger
Levi. Complex linearity extends pointwise fixation of $`nJ(\ker\gamma_r)`$
to the central wall directions. Its involution gives the required Cartan decomposition.
The construction retains the given embedding of the larger Levi.
$`\square`$
