---
id: unitary_shimura.type_a_upper_triangular_log_differential
title: The differential of the type A split logarithm
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_spherical_inducing_character
- unitary_shimura.type_a_upper_triangular_lie_group
---

# The differential of the type A split logarithm

**Proposition.** Let $`J`$ be a finite linearly ordered set, and let $`B`$
be the upper triangular subgroup of $`G=\mathrm{GL}(\mathbb R^J)`$
with the units atlas. Write $`\iota:B\hookrightarrow G`$ for the
inclusion. The split logarithm $`\ell:B\to\mathbb R^J`$, given by
$`\ell(b)_i=\log|b_{ii}|`$, is smooth. For $`Y\in T_1B`$, identify
$`d\iota_1(Y)\in T_1G`$ with its matrix via the derivative at the
identity of the inclusion of $`G`$ in the full matrix algebra. For every
$`i\in J`$,

$$
(d\ell_1(Y))_i=(d\iota_1(Y))_{ii}.
$$

**Proof.** The determinant of an upper triangular matrix is the
product of its diagonal entries. Every diagonal entry of $`b\in B`$ is
therefore nonzero. Its coordinate logarithm is smooth by composition
with the smooth inclusion and the linear coordinate map. At the
identity the diagonal entries equal one, and the derivative of
$`t\mapsto\log|t|`$ at one is one. The chain rule gives the formula.
$`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/type_a_upper_triangular_log_differential.md) contains the formal proof of this independent result.
