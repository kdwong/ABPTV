---
id: unitary_shimura.open_cell_translation
title: Translation and absolute convergence in the open cell
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.open_cell_formula
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.OpenCellTranslation
  declarations:
  - Langlands.RealCoveringGroups.OpenCellFormula.of_translation
  - Langlands.RealCoveringGroups.OpenCellFormula.integrable
  - Langlands.RealCoveringGroups.OpenCellFormula.nonzero_of_dense
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Translation and absolute convergence in the open cell

**Proposition.** Let $`\iota\colon\bar N\to G`$ be the inclusion of the
opposite unipotent radical, let $`\mu`$ be its Haar measure, and put
$`a_t=\exp(tH)`$ and $`c_t(n)=a_tna_t^{-1}`$. Write $`z=\nu(H)`$ and
$`r=\rho_P(H)`$. Suppose $`(c_t)_*\mu=e^{2rt}\mu`$ and $`c_t(n)\to1`$ as
$`t\to+\infty`$. Let $`\Phi_v,\Psi_f`$ be sections with values in a complex
vector space and its dual, respectively. Suppose

$$
 \Phi_v(a_t\iota(n))=e^{(z+r)t}\Phi_v(\iota(n)),\qquad
 m_{v,f}(t)=\int_{\bar N}\Psi_f(\iota(n))(\Phi_v(\iota(n)a_t))\thinspace d\mu(n).
$$

Assume measurability of the scalar integrands and put
$`B_{v,f}(n,u)=\Psi_f(\iota(u))(\Phi_v(\iota(n)))`$.
Assume the continuity, measurability and domination conditions of
[[node:unitary_shimura.open_cell_formula|the open cell formula]].
Then the formula holds with $`s(t)=e^{(r-z)t}`$ and
$`n\mapsto B_{v,f}(n,1)`$ is absolutely integrable.

**Proof.** Substitute $`c_t(n)`$ in the integral. The identity
$`\iota(c_t(n))a_t=a_t\iota(n)`$ and covariance give the factor
$`e^{(z+r)t}`$. Multiplying by $`s(t)`$ gives $`e^{2rt}`$, exactly the factor
in the pushforward of the measure. For the last assertion choose a
sequence tending to infinity along which measurability and the stated
bound hold. The pointwise limit is measurable up to null sets and
satisfies the same bound almost everywhere, since a countable union
of null sets has measure zero. $`\square`$

**Proposition.** Suppose $`\mu`$ is positive on nonempty open sets.
Fix $`f`$ and suppose that $`v\mapsto B_{v,f}(\cdot,1)`$ extends to a
family $`J`$ of functions on a space in which the original vectors have
dense image. Suppose $`u\mapsto\int J(u)\thinspace d\mu`$ is continuous and that
$`J(u_0)=b\phi`$ for some $`b\ne0`$ and some continuous integrable real
function $`\phi\geq0`$ with $`\phi(1)>0`$. Then the leading integral is
nonzero for some original vector.

**Proof.** The integral of $`\phi`$ is positive by continuity and positivity
of $`\mu`$ on open sets. A continuous scalar function vanishing on a dense
set vanishes at $`u_0`$, contradicting $`b\int\phi\thinspace d\mu\ne0`$. $`\square`$
