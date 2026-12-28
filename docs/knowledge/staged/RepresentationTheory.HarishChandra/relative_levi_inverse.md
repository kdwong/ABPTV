---
id: harish_chandra.relative_levi_inverse
title: Noncentral grading and inverse image at a wall
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_levi_face
- harish_chandra.positive_inverse
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviInverse
  declarations:
  - Langlands.HarishChandra.Parabolic.RelativeLevi.noncentral
  - Langlands.HarishChandra.Parabolic.RelativeLevi.inverse
---

# Noncentral grading and inverse image at a wall

**Proposition.** Suppose $`D=e_0J`$ has relative weights on the
lines of the $`\gamma_i`$. Let $`(\mathfrak l,H)`$ be the Levi pair
of the wall $`\ker\gamma_r`$. Suppose a nonzero multiple of
$`\gamma_r`$ occurs on a nonzero simultaneous vector and
$`\gamma_r(u)\ne0`$. Then $`nJ(u)`$ is noncentral in $`\mathfrak l`$.

Let $`\gamma_r(z)=0`$, $`\gamma_i(x)\gamma_i(z)>0`$ for $`i\ne r`$ and
$`\gamma_r(x)\gamma_r(u)>0`$. Given splittings over $`e_0,j,n`$
of respective gradings $`J(x),nJ(z),J(u)`$, the first is the
inverse image of the third in the second.

**Proof.** The indicated simultaneous vector centralizes all
tangent directions and therefore lies in the image of $`j`$.
Its weight at $`u`$ proves noncentrality. For the second assertion
the strict inequalities imply that the only vanishing form at
$`z`$ is $`\gamma_r`$. Thus the centralizer at $`z`$ is $`j(\mathfrak l)`$.
Use the formula for positive summands at a wall, followed by
the theorem on composition of the graded graphs. $`\square`$
