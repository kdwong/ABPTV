---
id: unitary_shimura.iwasawa_bounds
title: Iwasawa inequalities for the deformed scalar kernel
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.section_coefficients
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.IwasawaBounds
  declarations:
  - Langlands.RealCoveringGroups.Iwasawa.height_inequalities
  - Langlands.RealCoveringGroups.Iwasawa.positive_scale
  - Langlands.RealCoveringGroups.Iwasawa.kernel_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Iwasawa inequalities for the deformed scalar kernel

**Notation.** Fix the convention $`G=N_0 A_0 K_{\mathbb R}`$ for the
minimal Iwasawa decomposition, suppressing the compact part of the
minimal Levi. Let $`h_i`$ be the coordinates of the logarithm of the
$`A_0`$-component in simple coroots, modulo the split center. Let $`c_t`$
denote conjugation by the positive split direction, for $`t\ge0`$.

**Lemma.** Suppose a real coordinate $`h`$ at $`n`$ and $`c_t n`$ satisfies

$$
 e^{-d h(c_t n)}=1+\sum_j b_j e^{-r_j t},\qquad
 e^{-d h(n)}=1+\sum_j b_j,
$$

where $`d>0`$, $`b_j,r_j\ge0`$, and the sums are finite. Then
$`h(n)\le h(c_t n)\le0`$.

**Proof.** The first exponential lies between $`1`$ and the second
one. Apply strict monotonicity of the exponential and divide by
$`-d`$. $`\square`$

**Lemma.** Let $`\rho_i>0`$ and $`\lambda_i\ge0`$ be two finite families
of scalars. There exists $`0<\epsilon\le1`$ with
$`\rho_i-\epsilon\lambda_i\ge0`$ for all $`i`$. For any such choice
and any $`x_i\le y_i\le0`$ one has

$$
 \exp\left(\sum_i(\rho_i+\lambda_i)x_i+(\rho_i-\lambda_i)y_i\right)
 \le \exp\left(\sum_i(\rho_i+\epsilon\lambda_i)x_i\right).
$$

**Proof.** Choose $`\epsilon=(1+\sum_i\lambda_i/\rho_i)^{-1}`$.
For each index, subtract the exponent on the right from the one on
the left. The difference is
$`(1-\epsilon)\lambda_i(x_i-y_i)+(\rho_i-\epsilon\lambda_i)y_i\le0`$.
Sum and exponentiate. $`\square`$

In the [[node:unitary_shimura.section_coefficients|section estimate]],
$`\rho_i`$ are the simple coroot pairings of the minimal half sum and
$`\lambda_i`$ are those of the real part of the parameter. The first
lemma is conditional on the indicated norm expansions.
