---
id: unitary_shimura.analytic_compact_integral
title: Analyticity of a compact integral
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.analytic_coefficients
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.AnalyticCompactIntegral
  declarations:
  - Langlands.RealCoveringGroups.analytic_compact_integral
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Analyticity of a compact integral

**Lemma.** Let $`K_0`$ be compact with finite measure, and let $`b,b_1`$
be complex functions on $`\mathbb R\times K_0`$. Suppose that at each
$`t\in\mathbb R`$ there is a complex disc centred at $`t`$ and functions
$`F,G`$ of $`z,k`$ such that on its real diameter they restrict to
$`b,b_1`$. Suppose $`F(z,\cdot)`$ is continuous for each $`z`$ in the disc,
$`G`$ is jointly continuous on the closed disc times $`K_0`$ and
$`\partial_z F(z,k)=G(z,k)`$ in the disc. Then

$$
    m(t)=\int_{K_0} b(t,k)\thinspace dk
$$

is real analytic with $`m'(t)=\int_{K_0}b_1(t,k)\thinspace dk`$.

**Proof.** The function $`G`$ is bounded on the compact product.
The bound is integrable in $`k`$, uniformly on the disc. Differentiation
under the integral shows that the integral of $`F(z,\cdot)`$ is
holomorphic, with derivative the integral of $`G(z,\cdot)`$. Restrict
to the real diameter. $`\square`$
