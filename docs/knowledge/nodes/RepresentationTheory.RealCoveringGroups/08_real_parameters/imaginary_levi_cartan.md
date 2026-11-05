---
id: unitary_shimura.imaginary_levi_cartan
title: The Cartan Decomposition for the Imaginary-Parameter Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.imaginary_parameter_centralizer
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviCartan
  declarations:
    - Langlands.RealCoveringGroups.imaginaryLeviCorootSpan
    - Langlands.RealCoveringGroups.imaginaryLeviCenterCartan
    - Langlands.RealCoveringGroups.imaginaryParameterCentralizer_toSubmodule
    - Langlands.RealCoveringGroups.mem_imaginaryLeviCenterCartan_iff
    - Langlands.RealCoveringGroups.isCompl_imaginaryLeviCorootSpan_imaginaryLeviCenterCartan
    - Langlands.RealCoveringGroups.im_eq_zero_on_imaginaryLeviCorootSpan
    - Langlands.RealCoveringGroups.imaginaryParameterCentralizer_center_iff
    - Langlands.RealCoveringGroups.cartanInImaginaryCentralizer
    - Langlands.RealCoveringGroups.imaginaryLeviCorootSpan_eq_comap_derived
    - Langlands.RealCoveringGroups.imaginaryParameterCentralizer_ideal_eq_bot_of_isNilpotent_ad
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 8, decomposition preceding equation (8.2)
---

# The Cartan Decomposition for the Imaginary-Parameter Levi

Let \(\mathfrak g\) be a finite-dimensional real semisimple Lie algebra
with split Cartan subalgebra \(\mathfrak a\). For a complex-valued parameter
\(\nu\) on \(\mathfrak a\), let \(\mathfrak l\) denote the Lie centralizer of
the Killing-form dual of \(\operatorname{Im}\nu\). Let \(\Delta_0\) be the set
of roots \(\alpha\) for which \(\operatorname{Im}\nu(\alpha^\vee)=0\). Put
\[
\mathfrak a_0=\operatorname{span}_{\mathbb R}\{\alpha^\vee:\alpha\in\Delta_0\},
\qquad
\mathfrak z_0=\bigcap_{\alpha\in\Delta_0}\ker\alpha.
\]

**Proposition.** The Lie centralizer \(\mathfrak l\) is the sum of
\(\mathfrak a\) and the root spaces for \(\Delta_0\). Its center is
\(\mathfrak z_0\), and \(\mathfrak a\cap[\mathfrak l,\mathfrak l]=\mathfrak a_0\).
Moreover,
\(\mathfrak a=\mathfrak a_0\oplus\mathfrak z_0\), and the restriction of
\(\nu\) to \(\mathfrak a_0\) is real.

**Proof.** The Cartan preserves the Lie centralizer by the Jacobi identity.
Decompose the centralizer into its intersections with the Cartan weight
spaces. The zero weight space is \(\mathfrak a\), which is contained in the
centralizer. A nonzero weight space contributes exactly when its root lies
in \(\Delta_0\), by the
[[node:unitary_shimura.imaginary_parameter_centralizer|root-space criterion]].
An element of the center normalizes \(\mathfrak a\) and hence belongs to
\(\mathfrak a\), since a Cartan subalgebra is self-normalizing. An element of
\(\mathfrak a\) commutes with these root spaces precisely when each
corresponding root evaluates to zero on that element.

The restriction of the Killing form to the split Cartan is positive
definite. Indeed, its value on \((H,H)\) is the sum of the squares of the
root evaluations on \(H\), and the restriction is nondegenerate. The
Killing pairing with \(\alpha^\vee\) is a nonzero scalar multiple of
\(\alpha\), so \(\mathfrak z_0\) is the orthogonal complement of
\(\mathfrak a_0\). The direct sum follows from positive definiteness.
The imaginary part of \(\nu\) vanishes on the generators of
\(\mathfrak a_0\) and hence on the span.

For each root in \(\Delta_0\), the positive and negative root vectors of
an \(\mathfrak{sl}_2\)-triple lie in \(\mathfrak l\). Their bracket is the
coroot, so \(\mathfrak a_0\subseteq[\mathfrak l,\mathfrak l]\). Conversely,
invariance of the ambient Killing form implies that
\([\mathfrak l,\mathfrak l]\) is orthogonal to the center of \(\mathfrak l\).
Within \(\mathfrak a\), the orthogonal complement of \(\mathfrak z_0\) is
\(\mathfrak a_0\). This proves the equality. \(\square\)

**Proposition.** Let \(\mathfrak i\) be an ideal of \(\mathfrak l\).
If \(\operatorname{ad}_{\mathfrak g}(x)\) is nilpotent for every
\(x\in\mathfrak i\), then \(\mathfrak i=0\).

**Proof.** For \(H\in\mathfrak i\cap\mathfrak a\), nilpotence gives
\(\operatorname{tr}(\operatorname{ad}_{\mathfrak g}(H)^2)=0\).
By positive definiteness of the Killing form on \(\mathfrak a\), one has
\(H=0\).

The ideal \(\mathfrak i\) is invariant under \(\mathfrak a\), so it is
the sum of its intersections with the weight spaces. Suppose that
\(0\ne x\in\mathfrak i\cap\mathfrak g_\alpha\) for a nonzero root
\(\alpha\). Then \(\alpha\in\Delta_0\), so the opposite root space
\(\mathfrak g_{-\alpha}\) is contained in \(\mathfrak l\). The ambient
Killing form pairs opposite root spaces nondegenerately. Hence there is
\(y\in\mathfrak g_{-\alpha}\) with \(\kappa(x,y)\ne0\), where \(\kappa\)
denotes that form. The bracket \([x,y]\) equals \(\kappa(x,y)H_\alpha\),
where \(H_\alpha\in\mathfrak a\) is the Killing-form dual of \(\alpha\).
This gives a nonzero element of \(\mathfrak i\cap\mathfrak a\), a
contradiction. Every weight-space intersection is therefore zero.
\(\square\)
