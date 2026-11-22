---
id: unitary_shimura.orthogonal_spherical_bound
title: The Orthogonal Spherical Bound of Lemma 14.6
kind: theorem
status: blocked
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.spherical_fpp
- unitary_shimura.imaginary_levi_cartan
- unitary_shimura.type_b_original_cartan
verification:
  statement: accepted
  proof: gap
  alignment: pending
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OddOrthogonalGroup
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.TypeBCoroots
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalTypeBCoroots
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.ImaginaryTypeB
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Lemma146Original
  declarations:
  - Langlands.RealCoveringGroups.splitOddOrthogonalForm
  - Langlands.RealCoveringGroups.splitOddOrthogonalGroup
  - Langlands.RealCoveringGroups.splitOddOrthogonalGroup_opposite_signature
  - Langlands.RealCoveringGroups.exists_typeB_simple_coroot_pairings
  - Langlands.RealCoveringGroups.exists_original_typeB_simple_coroot_pairings
  - Langlands.RealCoveringGroups.typeB_imaginary_centralizer_root_decomposition
  - Langlands.RealCoveringGroups.lemma146_original_orthogonal
  - Langlands.RealCoveringGroups.lemma146_first_real_coordinate_le
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 14.6, pp. 745-746; Section 8, (8.3)(a)-(b), pp. 725-726
generality:
  reviewed: true
  prompt: Are complex parameters, the full orthogonal group, its actual coroot normalization, and the weak endpoint retained?
  verdict: The full bilinear isometry group, complex parameters, actual simple-coroot pairings, zero-imaginary root factor, and weak endpoint are retained in the statement. The earlier deduction is conditional on additional operator comparisons. The final general FPP deduction and the transport between the full orthogonal group and its special orthogonal quotient remain unfinished; the verified algebraic central projection alone does not establish this application.
tags:
- unitary-shimura
- abptv
---

# The Orthogonal Spherical Bound of Lemma 14.6

**Verification correction (21 November 2026).** The current formal deduction
retains additional operator conditions whose discharge under the agreed
hypotheses has not yet been verified. These conditions are proof obligations,
not additional admitted results. The earlier claim of completion under the
agreed hypotheses is withdrawn pending that work.

**Definition.** Let \(V=\mathbb R^{n+1}\oplus\mathbb R^n\) and put
\[
B((x,y),(x',y'))=x\cdot x'-y\cdot y'.
\]
The group \(O(n+1,n)\) is the full isometry subgroup of this bilinear
form in \(\operatorname{GL}(V)\). These are the objects denoted by
`splitOddOrthogonalForm` and `splitOddOrthogonalGroup`. Negating \(B\)
does not change its isometry subgroup, so the opposite signature convention
\(O(n,n+1)\) gives the same assertion. All components are retained.

Let \(J_G(\nu)\) be the distinguished spherical constituent of the
original normalized principal series of \(G=O(n+1,n)\).

**Admitted prerequisites.** The reduction (8.3)(a)--(b) passes unitarity
to the Levi centralizing the imaginary parameter and to its real semisimple
factors. The original Section 13 form and intertwining results are retained
exactly as in [[node:unitary_shimura.spherical_fpp|the general FPP theorem]]. The reduction
contains no coordinate inequality or FPP assertion.

**Lemma (ABPTV, Lemma 14.6).** Let \(\nu\in\mathbb C^n\). Suppose
that exactly the first \(r\geq1\) coordinates are real and that
\(\nu_1\geq\cdots\geq\nu_r\geq0\). If
\[
\nu_r>\tfrac12
\quad\text{or}\quad
\nu_i-\nu_{i+1}>1\text{ for some }1\leq i<r,
\]
then \(J_G(\nu)\) is not unitarizable.

**Proof.** Suppose that \(J_G(\nu)\) is unitary. Put
\(\zeta=\operatorname{Im}\nu\). The admitted reduction gives unitary
spherical constituents on the real semisimple factors of the Levi with
root system
\(\Phi_\zeta=\{\alpha:\langle\zeta,\alpha^\vee\rangle=0\}\).

The roots of type \(B_n\) are the signed coordinate weights and the
signed sums of two distinct coordinate weights. A root with one index
among the first \(r\) and the other outside has nonzero imaginary
coroot evaluation. Thus the centralizer root set splits into the full
\(B_r\) root set on the first block and roots on the complementary
block. In particular the first block is a direct root factor. This
decomposition is proved by `typeB_imaginary_centralizer_root_decomposition`.
The comparison with the imaginary-parameter Levi uses the actual Killing
identification recorded in [[node:unitary_shimura.imaginary_levi_cartan]].

The original type-\(B_r\) Cartan matrix and simple-root basis give
the simple-coroot pairings
\[
\nu_i-\nu_{i+1}\quad(1\leq i<r),\qquad 2\nu_r.
\]
The comparison `exists_original_typeB_simple_coroot_pairings` derives
these formulas in the project's original Cartan coordinates, using
[[node:unitary_shimura.type_b_original_cartan]]. They also hold in rank one.
The inherited real parameter is dominant. Applying the proved
[[node:unitary_shimura.spherical_fpp|spherical FPP theorem]] gives
\[
\nu_i-\nu_{i+1}\leq1\quad(1\leq i<r),\qquad 2\nu_r\leq1,
\]
contradicting either hypothesis. This completes the proof. \(\square\)

**Corollary.** Under the same ordering, unitarity implies
\(\nu_1\leq r-\tfrac12\leq n-\tfrac12\).

**Proof.** Sum the adjacent inequalities and use \(\nu_r\leq1/2\):
\[
\nu_1=\nu_r+\sum_{i=1}^{r-1}(\nu_i-\nu_{i+1})
\leq\tfrac12+(r-1)=r-\tfrac12.
\]
The necessary inequality permits equality. \(\square\)

The original formal unitarity predicate is
`SphericalPrincipalSeriesUnitarizable`. The principal declaration applies
the proved general FPP theorem with the primitive Section 13 inputs;
it does not retain a separate FPP hypothesis. The
[verification review](../../../reviews/spherical-fpp-lemma-14-6-2026-11-21.md)
records the exact hypotheses and the accepted deductions. The separate
metaplectic assertion [[result:14.8]] retains its own status.
