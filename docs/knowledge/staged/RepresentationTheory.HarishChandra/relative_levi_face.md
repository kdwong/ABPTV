---
id: harish_chandra.relative_levi_face
title: The two centralizers for a relative Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_levi
- harish_chandra.positive_face
- harish_chandra.graded_semisimple
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviFace
  declarations:
  - Langlands.HarishChandra.Parabolic.RelativeLevi.at_face
  - Langlands.HarishChandra.Parabolic.RelativeLevi.one_line
  - Langlands.HarishChandra.Parabolic.RelativeLevi.inner_centralizer
---

# The two centralizers for a relative Levi

**Proposition.** Suppose that the relative weights of $`D=e_0J`$
lie on the lines of $`(\gamma_i)`$, and let $`(\mathfrak l,H)`$ be
a Levi pair of the wall of $`\gamma_r`$. Let $`z`$ be a point at which
precisely $`\gamma_r`$ vanishes. Then
$`\mathfrak z_{\mathfrak g}(D(z))=j(\mathfrak l)`$ and the
relative weights of $`nJ`$ lie on the line of $`\gamma_r`$.
If $`\gamma_r(o)`$ and $`\gamma_r(u)`$ are nonzero, and opposite
parabolics over $`e_0`$ of grading $`J(o)`$ exist, then
$`\mathfrak z_{\mathfrak l}(nJ(u))=n(\mathfrak m)`$.

**Proof.** Every direction tangent to the wall has at least
the vanishing indices of $`z`$. The centralizer inclusion for
these directions and the defining equality for $`j`$ identify
the centralizer of $`D(z)`$. Restrict the weights to this
centralizer. The points $`u`$ and $`o`$ have the same vanishing
indices for the restricted family. Finally the centralizer
of $`D(o)`$ is $`e_0(\mathfrak m)`$ by opposition. Pulling it
back by the injection $`j`$ proves the last assertion. $`\square`$
