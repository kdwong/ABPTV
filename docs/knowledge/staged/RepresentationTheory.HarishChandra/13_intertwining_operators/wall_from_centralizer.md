---
id: unitary_shimura.wall_from_centralizer
title: The two inverse images from an unoriented wall Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.relative_wall_levi
- harish_chandra.relative_transverse
- harish_chandra.central_anti
- unitary_shimura.adjacent_face
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WallFromCentralizer
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.wall_from_centralizer
  - Langlands.RealCoveringGroups.StandardIntegral.wall_at_face
---

# The two inverse images from an unoriented wall Levi

**Theorem.** Let $`D=e_0J`$ have relative weights on the lines
of $`(\gamma_i)`$ with $`J`$ taking values in the compact-fixed
centre of the original reductive Levi. Suppose $`J(o)`$ grades
opposite parabolics with the prescribed compact stabilizer.
Let a Cartan involution with the specified fixed algebra reverse
$`D`$ and let a conjugate-linear Lie involution fix $`D`$. Suppose
the negative centre of the original Levi is contained in the
complex span of $`J`$ in the sense of the real and imaginary
decomposition.

Let the regular points $`x,y`$ of two chambers with the single
added negative index $`r`$ grade the respective parabolic
splittings. Suppose $`\gamma_r(o)=1`$, that a nonzero weight
on the line of $`\gamma_r`$ occurs and that the Levi pair
of $`\ker\gamma_r`$ is given. Then the two splittings admit a
common outer parabolic, the two opposite inner parabolics
and the full rank-one data of the wall Levi theorem. The compact
image of the larger Levi remains unchanged. The assertion holds
also if the sign conditions on the two chambers are given by a
point $`z`$ on the common open face with
$`\gamma_r(x)>0>\gamma_r(y)`$, $`\gamma_r(z)=0`$, and
$`\gamma_i(x),\gamma_i(y),\gamma_i(z)`$ of the same nonzero sign
for all $`i\ne r`$.

**Proof.** Take the intervening open face point supplied by
the lemma on adjacent chambers when it is not already given. The real transverse projection
gives the normalized derived element. Restriction of the
involution to the original Levi and the negative centre
hypothesis give its decomposition modulo the compact and
derived algebras by complexification of $`J`$. The theorem
on an oriented wall now applies. $`\square`$
