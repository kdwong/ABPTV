---
id: unitary_shimura.imaginary_parameter_centralizer
title: The Imaginary-Parameter Centralizer and Its Roots
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.associated_root_datum_and_cartan_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterCentralizer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterWeylSeparation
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
  - Langlands.RealCoveringGroups.imaginaryParameterElement_fixed_of_im_preserved
  - Langlands.RealCoveringGroups.parameter_coroot_not_real_of_rootSpace_not_le_imaginaryParameterCentralizer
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

Let \(\mathfrak g\) be a finite-dimensional real semisimple Lie algebra
with splitting Cartan subalgebra \(\mathfrak a\). Let \(B\) be the
restriction of its Killing form to \(\mathfrak a\), and let
\(\nu:\mathfrak a\to\mathbb C\) be real-linear.

**Definition.** Write \(H_\nu\in\mathfrak a\) for the unique element
such that \(B(H_\nu,X)=\operatorname{Im}\nu(X)\) for every
\(X\in\mathfrak a\). Its centralizer in \(\mathfrak g\) consists of
the elements \(Y\) satisfying \([H_\nu,Y]=0\).

**Proposition.** For each root \(\alpha\), the centralizer contains the
root space \(\mathfrak g_\alpha\) if and only if
\(\operatorname{Im}\nu(\alpha^\vee)=0\). The restriction of \(\nu\)
to the real span of the corresponding coroots is real-valued. If a
real-linear comparison sends a corresponding coroot to a positive multiple
of \(\alpha^\vee\), its transpose preserves this vanishing criterion.

**Proof.** Write \(H_\alpha\) for the \(B\)-dual of \(\alpha\). The
coroot is \(2H_\alpha/\alpha(H_\alpha)\), with nonzero denominator.
Symmetry of \(B\) gives
\[
\operatorname{Im}\nu(\alpha^\vee)
=B(\alpha^\vee,H_\nu)
=\frac{2}{\alpha(H_\alpha)}\alpha(H_\nu).
\]
For every \(Y\in\mathfrak g_\alpha\), the bracket \([H_\nu,Y]\) is
\(\alpha(H_\nu)Y\). Since a root space is nonzero, the assertion follows.
The real span is contained in the kernel of \(\operatorname{Im}\nu\).
Evaluation of the transpose on a corresponding coroot multiplies the
original value by the real coroot factor, which is nonzero. \(\square\)

**Proposition.** For every root \(\alpha\), one has
\(\alpha(H_\nu)\geq 0\) if and only if
\(\operatorname{Im}\nu(\alpha^\vee)\geq 0\).

**Proof.** The trace of the square of \(\operatorname{ad}Y\), for
\(Y\in\mathfrak a\), is the sum of the squares of its real root
eigenvalues counted with multiplicity. Hence \(B(Y,Y)\geq 0\). Taking
\(Y=\alpha^\vee\) gives
\[
0\leq B(\alpha^\vee,\alpha^\vee)
=\frac{2}{\alpha(H_\alpha)}\alpha(\alpha^\vee)
=\frac{4}{\alpha(H_\alpha)}.
\]
Since the denominator is nonzero, the factor
\(2/\alpha(H_\alpha)\) is positive. The preceding formula for
\(\operatorname{Im}\nu(\alpha^\vee)\) now gives the equivalence.
\(\square\)

**Proposition.** Fix a base of the root system and assume that
\(\operatorname{Im}\nu\) is nonnegative on every simple coroot. For every
coroot \(\beta^\vee\), the imaginary part of \(\nu(\beta^\vee)\) vanishes
if and only if \(\beta^\vee\) belongs to the real span of the simple coroots
on which \(\operatorname{Im}\nu\) vanishes.

**Proof.** A coroot is either a sum of simple coroots with nonnegative
integer coefficients or the negative of such a sum. If its image under
\(\operatorname{Im}\nu\) vanishes, every summand with nonzero coefficient
has zero image, since all images in the sum are nonnegative. Thus the
coroot belongs to the asserted span. The converse follows by linearity.
\(\square\)

**Proposition.** If \(\lambda\) is a complex-valued real-linear functional
on a real central Lie algebra, then \(|e^{\lambda(X)}|=1\) for every \(X\)
if and only if \(\operatorname{Re}\lambda=0\).

**Proof.** For each \(X\), the modulus is \(e^{\operatorname{Re}\lambda(X)}\),
which equals one exactly when \(\operatorname{Re}\lambda(X)=0\). \(\square\)

These assertions concern the Lie centralizer and the exponential of the
central parameter. Identification of the centralizer with the Lie algebra
of the standard Levi subgroup and the induction comparison are separate.

**Proposition.** Let \(e\) be a real Lie algebra automorphism of
\(\mathfrak g\) preserving \(\mathfrak a\). If
\(\operatorname{Im}\nu\circ e|_{\mathfrak a}=\operatorname{Im}\nu\),
then \(e(H_\nu)=H_\nu\).

**Proof.** For every \(X\in\mathfrak a\), invariance of the Killing form
under \(e\) gives
\[
B(eH_\nu,eX)=B(H_\nu,X)=\operatorname{Im}\nu(X)
=\operatorname{Im}\nu(eX)=B(H_\nu,eX).
\]
The restriction of \(B\) to \(\mathfrak a\) is nondegenerate and
\(e\mathfrak a=\mathfrak a\). Thus \(eH_\nu=H_\nu\). \(\square\)

**Corollary.** For every root \(\alpha\) whose root space is outside the
Lie centralizer of \(H_\nu\), the value \(\nu(\alpha^\vee)\) is nonreal.

**Proof.** If \(\nu(\alpha^\vee)\) were real, the root-space criterion
would place the root space in the Lie centralizer. \(\square\)
