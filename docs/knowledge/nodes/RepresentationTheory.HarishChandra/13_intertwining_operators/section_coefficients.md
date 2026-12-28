---
id: unitary_shimura.section_coefficients
title: The leading integral on a real open cell
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.open_cell_translation
- unitary_shimura.real_multipliers
- unitary_shimura.finite_nonvanishing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.SectionCoefficients
  declarations:
  - Langlands.RealCoveringGroups.OpenCellFormula.of_sections
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The leading integral on a real open cell

**Notation.** Take the real compact quotient $`X`$ and the algebraic
compact groups $`H,K`$ as in [[node:unitary_shimura.real_multipliers|real
multipliers]]. Let $`\kappa\colon\bar N\hookrightarrow X`$ be the open
cell, $`\iota\colon\bar N\to G`$ its subgroup inclusion and $`dn`$ a
measure positive on nonempty open sets. Assume the hypotheses of
[[node:unitary_shimura.finite_nonvanishing|nonvanishing on sections]]
on the compact realization with evaluation $`q\colon V\to E`$ and
test map $`e\colon F\to E^\vee`$. Let $`S`$ be a complex vector space
containing the values of the sections, and let
$`\Phi_v\colon G\to S`$, $`\Psi_f\colon G\to S^*`$ satisfy

$$
 \Psi_f(1)(\Phi_v(1))=e(f)(q(v)),\qquad e(f)=0\Longrightarrow\Psi_f(1)=0.
$$

For every $`n\in\bar N`$ suppose there are $`k_n\in K_{\mathbb R}`$ above
$`\kappa(n)`$ and a linear map $`L_n\colon E\to S`$ such that
$`\Phi_v(\iota n)=L_n(q(k_n v))`$ for all $`v`$. Write
$`B_{v,f}(n,u)=\Psi_f(\iota u)(\Phi_v(\iota n))`$.

**Theorem.** Suppose $`a_t\in G`$ contracts $`\bar N`$ by conjugation,
with measurable maps $`c_t(n)=a_t n a_t^{-1}`$ pushing $`dn`$ forward
to $`e^{2rt}dn`$. Suppose

$$
 \Phi_v(a_t\iota n)=e^{(z+r)t}\Phi_v(\iota n),\qquad
 m_{v,f}(t)=\int_{\bar N}\Psi_f(\iota n)(\Phi_v(\iota n\thinspace a_t))\thinspace dn .
$$

Assume the integrands are measurable, $`B_{v,f}`$ is continuous in its
first argument at second argument $`1`$ and continuous in the second
argument at $`1`$, and $`B_{v,f}(n,c_t(n))`$ is eventually measurable
with an integrable majorant independent of large $`t`$. Then the open
cell formula holds with rescaling $`e^{(r-z)t}`$. In particular

$$
 \lim_{t\to\infty}e^{(r-z)t}m_{v,f}(t)
 =\int_{\bar N}\Psi_f(1)(\Phi_v(\iota n))\thinspace dn.
$$

The scalar integrand vanishes on $`\ker e`$ and at least one scalar
integral is nonzero.

**Proof.** The [[node:unitary_shimura.open_cell_translation|change of
variables]] gives the formula and absolute integrability. For each
test, take $`\ell_{n,f}=\Psi_f(1)\circ L_n`$. The hypotheses of
nonvanishing on sections hold, so some scalar integral is nonzero.
The assertion about $`\ker e`$ follows from evaluation at $`1`$. Apply
dominated convergence to obtain the limit. $`\square`$
