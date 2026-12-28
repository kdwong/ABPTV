---
id: unitary_shimura.dual_sections
title: Translated sections and the algebraic contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.translated_coefficient
- harish_chandra.canonical_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.DualSections
  declarations:
  - Langlands.RealCoveringGroups.dual_sections
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Translated sections and the algebraic contragredient

Let $`V,W`$ be rational modules for the reductive compact complexification
$`K`$, with actions $`\rho,\tau`$. Let $`F\subset V^*`$ be a subspace and
$`b:W\longrightarrow F`$ a $`K`$-equivariant isomorphism for the dual action.
Let $`\Phi_v,\Psi_w`$ be sections as in
[[node:unitary_shimura.translated_coefficient|the translated coefficient formula]].
On the compact real form they have values $`q(\rho(k)v)`$ and
$`q'(\tau(k)w)`$, respectively. Suppose that the pairings $`b(w)(v)`$ and
$`q'(w)(q(v))`$ agree on the $`K`$-invariants in $`W\otimes V`$.

**Proposition.** Suppose that the compact and open cell measures,
the density character and the regularity of the translated pair satisfy
the hypotheses of the translated coefficient formula, and that $`a_0=1`$.
Then for every $`v\in V`$ and $`f\in F`$ the integral

$$
 m_{v,f}(t)=\int_{\bar N}\Psi_{b^{-1}f}(n)(\Phi_v(n a_t))\thinspace dn
$$

is real analytic, has initial value $`f(v)`$ and derivative $`m_{Dv,f}(t)`$,
where $`D`$ is the infinitesimal operator for the translation.

**Proof.** Equivariance gives
$`b(\tau(k)w)(\rho(k)v)=b(w)(v)`$. At $`t=0`$ the translated
pair is $`q'(\tau(k)w)(q(\rho(k)v))`$. Apply the translated
coefficient formula and substitute $`w=b^{-1}f`$. The substitution
is linear and independent of $`t`$. $`\square`$
