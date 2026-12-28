---
id: unitary_shimura.translated_sections
title: The paired sections in compact and open cell coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_chart
- unitary_shimura.analytic_along
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.TranslatedSections
  declarations:
  - Langlands.RealCoveringGroups.translated_sections
  - Langlands.RealCoveringGroups.translated_integral
  - Langlands.RealCoveringGroups.contracted_measurable
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The paired sections in compact and open cell coordinates

**Definition.** Let $`P_0\subset G_0`$ be a real parabolic, $`K_0`$ a
compact subgroup, and $`\sigma,\sigma'`$ representations of $`P_0`$ on a
complex vector space $`S`$ and its dual, satisfying

$$
       (\sigma'(p)\xi)(\sigma(p)x)=d(p)\xi(x).
$$

For normalized induction the scalar $`d(p)`$ is the absolute determinant
of the adjoint action of $`p`$ on the nilradical. Let $`\Phi_v,\Psi_w`$
be sections depending linearly on $`v,w`$, equivariant on the left for
$`\sigma,\sigma'`$, respectively. Take $`a_t\in G_0`$. The translated
pair of sections is the bilinear function

$$
       C(v,w;t,k)=\Psi_w(k)(\Phi_v(k a_t)),\qquad k\in K_0 .
$$

**Proposition.** Assume $`C`$ is continuous in $`k`$. In the notation of
the [[node:unitary_shimura.compact_chart|compact quotient lemma]], let
$`R=K_0`$ and write $`\pi`$ for the quotient map. If $`\pi(k)=\pi(l)`$,
assume $`k=p l`$ with $`p\in P_0`$ and $`d(p)=1`$. For each $`n`$ of the
opposite radical write $`n=p k`$ with $`\pi(k)=\kappa(n)`$ and
$`d(p)=J(n)`$, where $`J`$ is the given density. Then
$`n\mapsto\Psi_J(n)(\Phi_v(n a_t))`$ is measurable and integrable and

$$
    \int_{K_0} C(v,w;t,k)\thinspace dk
        =\int_{\bar N_0}\Psi_J(n)(\Phi_v(n a_t))\thinspace dn .
$$

**Proof.** By the covariance identity the left integrand has equal
values on fibres of $`\pi`$. The right integrand is its descended value
at $`\kappa(n)`$ multiplied by the density. This gives measurability.
Apply the compact quotient lemma. $`\square`$

**Lemma.** If $`c(n)a=a n`$ and $`\Phi_v(a n)=z\Phi_v(n)`$ with
$`z\ne0`$, measurability of $`y\mapsto\Psi_w(y)(\Phi_v(y a))`$ and
almost everywhere measurability of $`c`$ imply almost everywhere strong
measurability of $`\Psi_w(c(n))(\Phi_v(n))`$.

**Proof.** Compose the measurable function with $`c`$ and divide by
$`z`$. $`\square`$
