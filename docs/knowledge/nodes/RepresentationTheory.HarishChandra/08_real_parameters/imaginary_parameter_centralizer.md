---
id: unitary_shimura.imaginary_parameter_centralizer
title: The Imaginary-Parameter Centralizer and Its Roots
kind: proposition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.associated_root_datum_and_cartan_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ImaginaryParameterCentralizer
  declarations:
  - Langlands.RealCoveringGroups.imaginaryParameterElement
  - Langlands.RealCoveringGroups.imaginaryParameterCentralizer
  - Langlands.RealCoveringGroups.root_imaginaryParameterElement_eq_zero_iff
  - Langlands.RealCoveringGroups.root_imaginaryParameterElement_nonneg_iff
  - Langlands.RealCoveringGroups.mem_imaginaryParameterCentralizer_iff
  - Langlands.RealCoveringGroups.rootSpace_le_imaginaryParameterCentralizer_iff
  - Langlands.RealCoveringGroups.im_eq_zero_of_mem_span_of_coroots
  - Langlands.RealCoveringGroups.coroot_mem_span_vanishing_simple_iff
  - Langlands.RealCoveringGroups.im_transpose_coroot_eq_zero_iff
  - Langlands.RealCoveringGroups.norm_exp_parameter_eq_one_iff
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proof of Proposition 8.1, pp. 724–726
---

# The Imaginary-Parameter Centralizer and Its Roots

Let $`\mathfrak g`$ be a finite-dimensional real semisimple Lie algebra with splitting Cartan
subalgebra $`\mathfrak a`$. Write $`B`$ for the restriction of the Killing form to $`\mathfrak a`$. For a
real-linear $`\nu:\mathfrak a\to\mathbb C`$, define $`H_\nu`$ by $`B(H_\nu,X)=\mathrm{Im}\nu(X)`$
for every $`X\in\mathfrak a`$. The Lie centralizer is $`\mathfrak l_\nu=\ker(\mathrm{ad}H_\nu)`$.

**Proposition.** For each root $`\alpha`$, the numbers $`\mathrm{Im}\nu(\alpha^\vee)`$ and
$`\alpha(H_\nu)`$ have the same sign. In particular $`\mathfrak g_\alpha\subseteq\mathfrak l_\nu`$
exactly when $`\nu(\alpha^\vee)`$ is real. On the span of such coroots $`\nu`$ is real-valued. Pullback
under a real-linear map sending a coroot to a positive multiple of $`\alpha^\vee`$ preserves the sign
criterion.

**Proof.** For $`X\in\mathfrak a`$, $`B(X,X)`$ is the sum of the squares of the real eigenvalues of
$`\mathrm{ad}X`$, counted with multiplicity. Equality forces $`X`$ to be central, hence zero. If
$`H_\alpha`$ is the $`B`$-dual of $`\alpha`$, then

$$
\mathrm{Im}\nu(\alpha^\vee)
 = B\negthinspace\left(H_\nu,\frac{2H_\alpha}{B(H_\alpha,H_\alpha)}\right)
 = \frac{2\alpha(H_\nu)}{B(H_\alpha,H_\alpha)}.
$$

On the nonzero space $`\mathfrak g_\alpha`$, $`\mathrm{ad}H_\nu`$ acts by $`\alpha(H_\nu)`$. The
assertions on the span and on pullback follow by linearity. $`\square`$

**Corollary.** Suppose $`\mathrm{Im}\nu`$ is nonnegative on a base of simple coroots. The
coroots annihilated by $`\mathrm{Im}\nu`$ are exactly those in the real span of the simple
coroots it annihilates.

**Proof.** Up to sign, a coroot is a nonnegative integral combination of simple coroots. Its image
vanishes precisely when each summand with positive coefficient has vanishing image. The converse
inclusion follows by linearity. $`\square`$

**Corollary.** An automorphism of $`\mathfrak g`$ preserving $`\mathfrak a`$ and $`\mathrm{Im}\nu`$
fixes $`H_\nu`$. For a complex-valued real-linear functional $`\lambda`$ on a real central Lie algebra,
the character $`X\mapsto e^{\lambda(X)}`$ has modulus one everywhere precisely when
$`\mathrm{Re}\lambda=0`$.

**Proof.** Invariance of $`B`$ gives $`B(eH_\nu,eX)=\mathrm{Im}\nu(X)=B(H_\nu,eX)`$ for all
$`X\in\mathfrak a`$. Nondegeneracy gives $`eH_\nu=H_\nu`$. The character assertion follows from
$`|e^{\lambda(X)}|=e^{\mathrm{Re}\lambda(X)}`$. $`\square`$

The original auxiliary statements are recorded in the reference edition. [imaginaryParameterElement_fixed_of_im_preserved](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ImaginaryParameterWeylSeparation.lean#L18) · [parameter_coroot_not_real_of_rootSpace_not_le_imaginaryParameterCentralizer](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ImaginaryParameterWeylSeparation.lean#L47).
