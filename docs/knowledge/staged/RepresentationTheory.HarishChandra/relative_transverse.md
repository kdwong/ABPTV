---
id: harish_chandra.relative_transverse
title: Real projection of a transverse parameter to the derived algebra
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.derived_involutions
- harish_chandra.relative_levi_parabolics
- harish_chandra.relative_levi_inverse
- harish_chandra.fixed_complex_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeTransverse
  declarations:
  - Langlands.HarishChandra.Parabolic.RelativeLevi.transverse
---

# Real projection of a transverse parameter to the derived algebra

**Theorem.** Let $`(\mathfrak l,H)`$ be the Levi pair of the wall
$`\ker\gamma_r`$. Suppose that the relative weights of $`D=e_0J`$
lie on the given lines, the line of $`\gamma_r`$ occurs, there
is an open face point of the wall, $`\gamma_r(o)=1`$, and
$`J(o)`$ grades a pair of opposite parabolics over $`e_0`$. Suppose
the ambient Cartan involution $`\theta`$ fixes precisely the compact
algebra and reverses $`D`$. Assume an ambient conjugate-linear Lie
involution $`\sigma`$ fixes $`D`$ pointwise. Suppose every central
$`X`$ of $`\mathfrak m`$ with $`\theta e_0(X)=-e_0(X)`$ is of the
form $`J(v)+iJ(w)`$ for real $`v,w`$. Then there is a real $`u`$ such
that

$$
\gamma_r(u)=1,\qquad nJ(u)\in[\mathfrak l,\mathfrak l].
$$

**Proof.** Decompose $`nJ(o)=Z+Y`$ into its central and derived
components in $`\mathfrak l`$. The involutions preserve the larger
Levi since it is the centralizer of a real direction reversed by
$`\theta`$. Hence $`jY`$ is real and belongs to the negative eigenspace.
Since $`nJ(o)`$ centralizes $`n(\mathfrak m)`$, so does $`Y`$.
The inner centralizer theorem implies $`Y=nX`$ for a central
$`X\in\mathfrak m`$. Thus $`jY`$ lies in the complex span of the real
vectors $`D(v)`$. Taking real parts expresses it as $`D(u)`$ with
$`u`$ real. Now $`nJ(o-u)=Z`$ is central, so $`\gamma_r(o-u)=0`$
by occurrence of the weight line. This proves the assertion.
$`\square`$
