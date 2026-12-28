---
id: unitary_shimura.translated_coefficient
title: Matrix coefficients from pairs of equivariant sections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.translated_sections
- unitary_shimura.analytic_along
- unitary_shimura.compact_haar
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.TranslatedCoefficient
  declarations:
  - Langlands.RealCoveringGroups.translated_coefficient
  - Langlands.RealCoveringGroups.IsAnalyticCoefficient.change_right
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Matrix coefficients from pairs of equivariant sections

**Proposition.** Retain the hypotheses and notation on the
[[node:unitary_shimura.translated_sections|two equivariant sections]].
Suppose the compact group maps densely in the Zariski topology to
the complex compact factor $`K`$, with the continuity and Haar
normalization of [[node:unitary_shimura.compact_haar|the compact
average]]. Let $`V,W`$ be rational $`K`$-modules. Write $`B,Q`$ for
bilinear forms on $`W\times V`$ such that $`B`$ is invariant and their
linear extensions agree on $`(W\otimes V)^K`$. Suppose

$$
   C(v,w;0,k)=Q(kw,kv)
$$

and that for each $`w`$ the family of translated pairs is
[[node:unitary_shimura.analytic_along|analytic along]] an
endomorphism $`D`$ of $`V`$. Then

$$
     m(v,w;t)=\int_{\bar N_0}\Psi_w(n)(\Phi_v(n a_t))\thinspace dn
$$

is bilinear and real analytic in $`t`$, with $`m(v,w;0)=B(w,v)`$
and $`\partial_t m(v,w;t)=m(Dv,w;t)`$. The integrand is measurable.

**Proof.** The translated integral is the compact integral of $`C`$.
The compact average gives its value at zero. The analytic compact
integral lemma proves the claims on the derivative and analyticity.
$`\square`$

**Lemma.** For a linear map $`b\colon F\to W`$, replacing $`w`$ by $`bf`$
in an analytic matrix coefficient gives an analytic matrix coefficient
with initial pairing $`(v,f)\mapsto B(bf,v)`$.

**Proof.** Precompose the second linear argument with $`b`$ in each
identity. $`\square`$
