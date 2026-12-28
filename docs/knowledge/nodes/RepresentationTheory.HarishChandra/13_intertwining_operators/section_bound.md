---
id: unitary_shimura.section_bound
title: Passage from a single Levi coefficient to the section estimate
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_bound
- unitary_shimura.translated_sections
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.SectionBound
  declarations:
  - Langlands.RealCoveringGroups.section_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Passage from a single Levi coefficient to the section estimate

Let $`\Phi_v,\Psi_w`$ be linearly parametrized real parabolic sections
transforming under representations $`\sigma,\delta`$ of the real parabolic
group $`P_0`$ on $`S,S^*`$ respectively. On the compact group suppose their
values are $`q(\rho(k)v)`$ and $`q'(\tau(k)w)`$, where $`q,q'`$ are linear
and $`\rho,\tau`$ are rational actions of the compact complexification.
Assume regular functions are continuous on the compact real form.
Write the Iwasawa decomposition of $`n\in\bar N`$ as $`y(n)k(n)`$,
where $`y(n)\in P_0`$.

**Proposition.** Suppose that for every fixed pair of vectors $`v,w`$
the scalar functions

$$
  \big(\delta(y(c_t n))q'(w)\big)
   \big(\sigma(y(n))q(v)\big)
$$

have an integrable majorant for all sufficiently large $`t`$, almost
everywhere in $`n`$. Then the same assertion holds for
$`\Psi_w(c_t n)(\Phi_v(n))`$.

**Proof.** Parabolic equivariance identifies the latter expression
with the former applied to $`\rho(k(n))v`$ and $`\tau(k(c_t n))w`$.
For fixed $`t,n`$ the expression is bilinear in the two vectors.
Apply [[node:unitary_shimura.compact_bound|the compact orbit bound]]. $`\square`$
