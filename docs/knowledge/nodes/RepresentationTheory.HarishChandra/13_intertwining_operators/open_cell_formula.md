---
id: unitary_shimura.open_cell_formula
title: The weak integral in the open cell
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.open_cell_limit
- unitary_shimura.analytic_coefficients
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.OpenCellFormula
  declarations:
  - Langlands.RealCoveringGroups.OpenCellFormula
  - Langlands.RealCoveringGroups.OpenCellFormula.leading
  - Langlands.RealCoveringGroups.OpenCellFormula.nonzero_of_approximation
  - Langlands.RealCoveringGroups.IsAnalyticCoefficient.linear_of_limit
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The weak integral in the open cell

**Definition.** Let $`V,F`$ be complex vector spaces, $`\bar N`$ a topological
group with measure $`\mu`$, $`c_t\colon\bar N\to\bar N`$ a family of contractions
to $`1`$ as $`t\to+\infty`$, and $`s\colon\mathbb R\to\mathbb C`$.
For the two induced representations put
$`B_{v,f}(n,u)=\langle v(n),f(u)\rangle`$ in their smooth realizations.
The rescaled open cell formula for a coefficient $`m`$ is

$$
 s(t)m_{v,f}(t)=\int_{\bar N} B_{v,f}(n,c_t(n))\thinspace d\mu(n).
$$

Require continuity in $`u`$ at $`1`$ and, for each $`v,f`$ and all sufficiently
large $`t`$, measurability in $`n`$ and domination in absolute value by one
integrable function of $`n`$. The scale and contraction for normalized
induction are specified in [[node:unitary_shimura.open_cell_limit|the change of variables]].

**Proposition.** Under these conditions the limit of the left hand side is

$$
 L(v,f)=\int_{\bar N}B_{v,f}(n,1)\thinspace d\mu(n).
$$

If for some $`f`$ a function with nonzero integral is the almost everywhere
limit of $`B_{v_j,f}(\cdot,1)`$ with an integrable majorant, then
$`L(v,f)\ne 0`$ for some $`v`$. If $`e\colon F\to E^*`$ separates $`E`$ and
$`L(v,f)=(ef)(\beta(v))`$ for all $`v,f`$, then $`\beta`$ is linear.

**Proof.** The first assertion follows by dominated convergence. The same
theorem applied to the approximating sequence gives the second, since a
sequence of zero integrals cannot have nonzero limit. The map $`v\mapsto L(v,f)`$
is linear by uniqueness of the limit of $`s(t)m_{v,f}(t)`$ and bilinearity
of $`m`$. Thus $`ef`$ annihilates $`\beta(v+w)-\beta(v)-\beta(w)`$ and
$`\beta(zv)-z\beta(v)`$ for each $`f`$. Separation proves the last assertion.
$`\square`$
