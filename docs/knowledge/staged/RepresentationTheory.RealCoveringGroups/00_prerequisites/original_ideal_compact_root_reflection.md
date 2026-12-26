---
id: unitary_shimura.original_ideal_compact_root_reflection
title: Original compact reflections in an ideal
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.original_ideal_compact_rotations
  - unitary_shimura.compact_imaginary_root_reflections
  - unitary_shimura.noncompact_coroot_difference
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealCompactRootReflection
  declarations:
    - Langlands.RealCoveringGroups.exists_compact_ideal_conjugates_coroots_of_compact_reflection
    - Langlands.RealCoveringGroups.exists_compact_ideal_conjugates_noncompact_coroots_of_difference
verification: {}
---

# Original compact reflections in an ideal

Retain the original connected compact group \(K\), smooth homomorphism
\(p:K\to G\), invariant ideal \(\mathfrak q\), restricted involution,
and full fixed differential range of the original ideal rotation theorem.
Assume the restricted involution is Cartan. Let \(\mathfrak b\) be a
real Cartan with Cartan complexification.

**Theorem.** For each compact imaginary root \(\delta\) there is \(k\in K\)
whose adjoint restriction induces the reflection in \(\delta\) on
\(\mathfrak b_{\mathbb C}\), and therefore on all its canonical coroots.

**Proof.** Choose the normalized compact root triple
\((\delta^\vee,E,F)\), with \(U=(E-F)/2\) real and fixed by the
involution. For \(H\in\mathfrak b_{\mathbb C}\), its triple relations give
\[
(\operatorname{ad}U)^2H=-\tfrac12\delta(H)\delta^\vee,
\qquad (\operatorname{ad}U)^3H=-\operatorname{ad}U(H).
\]
The original compact rotation through angle \(\pi\) therefore sends
\(H\) to \(H-\delta(H)\delta^\vee\). The canonical coroot reflection
formula proves the second assertion. \(\square\)

**Corollary.** Suppose the involution fixes \(\mathfrak b_{\mathbb C}\)
pointwise. If noncompact roots \(\beta,\gamma\) have difference a root
\(\delta=\beta-\gamma\), with
\(\langle\delta,\beta^\vee\rangle=2\) and
\(\langle\beta,\delta^\vee\rangle=1\), some \(k\in K\) sends
\(\beta^\vee\) to \(\gamma^\vee\).

**Proof.** The opposite root of \(\gamma\) is noncompact. The bracket of
the root spaces of \(\beta\) and \(-\gamma\) is the root space of
\(\delta\); hence \(\delta\) is compact. Its reflection sends
\(\beta\) to \(\gamma\). Apply the theorem. \(\square\)
