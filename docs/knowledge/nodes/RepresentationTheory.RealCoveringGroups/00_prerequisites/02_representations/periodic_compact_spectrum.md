---
id: unitary_shimura.periodic_compact_spectrum
title: Spectra of periodic one-parameter subgroups
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_representation_differential
- unitary_shimura.normalized_root_rotations
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Paragraph immediately preceding Remark 4.10, p. 712
generality:
  reviewed: true
  prompt: Is the differential obtained from the actual representation and the actual curve, with the period explicitly assumed?
  verdict: This general periodicity theorem does not assert construction of any rank-one period.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
  declarations:
  - Langlands.RealCoveringGroups.imaginaryFiniteRepresentationDifferential_intertwines_of_curves
  - Langlands.RealCoveringGroups.periodic_imaginary_differential_eigenvalue
  - Langlands.RealCoveringGroups.orbit_hasDerivAt_zero
  - Langlands.RealCoveringGroups.two_pi_period_imaginary_eigenvalue
  - Langlands.RealCoveringGroups.four_pi_period_imaginary_eigenvalue
---

# Spectra of periodic one-parameter subgroups

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Paragraph immediately preceding [Remark 4.10](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 712. ABPTV states the integral or half-integral spectrum of the root generators there. The present theorem proves the general spectral consequence of a specified positive period; existence of the root periods is a separate assertion.

Let $`K`$ be a real Lie group, let $`V`$ be a finite-dimensional complex vector space, and let $`\mu`$ be a smooth representation of $`K`$ on $`V`$. Let $`\gamma:\mathbb R\to K`$ be a smooth one-parameter subgroup, and put $`X=d\gamma_0(1)`$. The differential $`d\mu`$ is the actual differential of the orbit maps, extended complex linearly.

**Theorem.** Suppose $`T>0`$ and $`\gamma(T)=1`$. For every eigenvalue $`\lambda\in\mathbb C`$ of $`d\mu(iX)`$, there exists $`n\in\mathbb Z`$ such that

$$
\lambda=\frac{2\pi n}{T}.
$$

In particular, a period $`2\pi`$ gives integral eigenvalues and a period $`4\pi`$ gives half-integral eigenvalues.

**Proof.** Let $`v\ne0`$ satisfy $`d\mu(iX)v=\lambda v`$. Differentiating the actual curve $`t\mapsto\mu(\gamma(t))v`$ and using the subgroup law gives

$$
\mu(\gamma(t))v=e^{-i\lambda t}v.
$$

Indeed, multiplication by $`e^{i\lambda t}`$ gives a differentiable vector-valued function with zero derivative, whose value at zero is $`v`$. Evaluation at $`T`$ yields $`e^{i\lambda T}=1`$. The kernel of the complex exponential is $`2\pi i\mathbb Z`$, and the asserted formula follows. $`\square`$

The existence of the periods of the normalized rank-one rotations is a separate assertion.

**Lemma.** Let $`\rho`$ and $`\sigma`$ be smooth finite-dimensional
complex representations of Lie groups $`K`$ and $`L`$, respectively. Let
$`\gamma:\mathbb R\to K`$ and $`\eta:\mathbb R\to L`$ be smooth curves
through the identity at zero. Suppose a complex-linear map $`F`$ satisfies
$`F\rho(\gamma(t))=\sigma(\eta(t))F`$ for every $`t\in\mathbb R`$.
Then $`F`$ intertwines the imaginary differentials at
$`d\gamma_0(1)`$ and $`d\eta_0(1)`$.

**Proof.** Differentiate the displayed operator identity on each vector
at $`t=0`$ and multiply by $`i`$. $`\square`$
