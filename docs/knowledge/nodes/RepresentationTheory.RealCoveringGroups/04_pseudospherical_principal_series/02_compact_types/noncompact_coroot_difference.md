---
id: unitary_shimura.noncompact_coroot_difference
title: Conjugacy of noncompact coroots through a difference root
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.noncompact_root_sum
  - unitary_shimura.compact_imaginary_root_reflections
  - unitary_shimura.highest_weight_spectral_comparison
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NoncompactCorootDifference
  declarations:
    - Langlands.RealCoveringGroups.exists_preimageIdentity_conjugates_noncompact_coroots_of_difference
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Conjugacy of noncompact coroots through a difference root

Let \(p:\widetilde G\to G\) be a smooth central double cover of
finite-dimensional real Lie groups with semisimple Lie algebras. Suppose
that \(G\) admits a faithful smooth real matrix representation. Let
\(\Theta\) be a smooth group automorphism with smooth inverse whose
differential is a Cartan involution. Let \(\vartheta\) be the corresponding
involution on \(\operatorname{Lie}(\widetilde G)\), and put
\(\widetilde K=p^{-1}(G^\Theta)\).

**Proposition.** Let \(\mathfrak b\) be a real Cartan subalgebra fixed
pointwise by \(\vartheta\). Suppose that \(\beta,\gamma\) are noncompact
roots of \(\mathfrak b_{\mathbb C}\), that \(\delta=\beta-\gamma\) is a
root, and that
\[
\delta(\beta^\vee)=2,\qquad \beta(\delta^\vee)=1.
\]
There exists \(k\in\widetilde K^0\) such that
\[
\operatorname{Ad}(k)\beta^\vee=\gamma^\vee.
\]

**Proof.** The root \(-\gamma\) is noncompact. Apply
[[node:unitary_shimura.noncompact_root_sum|the sum-root lemma]] to
\(\delta=\beta+(-\gamma)\) to conclude that \(\delta\) is compact.
Moreover,
\[
s_\delta\beta=\beta-\beta(\delta^\vee)\delta
=\beta-\delta=\gamma.
\]
The [[node:unitary_shimura.compact_imaginary_root_reflections|compact reflection theorem]]
supplies an element \(k\in\widetilde K^0\) whose
adjoint action takes \(\beta^\vee\) to
\((s_\delta\beta)^\vee=\gamma^\vee\). This proves the assertion.
\(\square\)

In the standard root system of type \(B_r\), two nonparallel short
roots \(\beta,\gamma\) are orthogonal unit vectors. Their difference
\(\delta\) is a long root with squared length two. Thus the two displayed
Cartan integers are respectively two and one. The proposition gives the
comparison required for the noncompact short roots once the compact
Cartan and the selected noncompact short root have been constructed.
