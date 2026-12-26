---
id: unitary_shimura.original_ideal_split_conjugacy
title: Original compact conjugacy into an ideal split Cartan
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.connected_adjoint_ideals
  - unitary_shimura.compact_differential_derived_ideal
  - unitary_shimura.compact_adjoint_conjugacy
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealSplitConjugacy
  declarations:
    - Langlands.RealCoveringGroups.exists_compact_ideal_adjoint_mem_splitCartan
verification: {}
---

# Original compact conjugacy into an ideal split Cartan

Let \(G,K,p,\theta\) have the original compact ideal conjugacy
hypotheses. Suppose that \(\operatorname{Lie}G\) is reductive,
\(d\theta\) negates its center, and its restriction to the derived
ideal is a Cartan involution. Let \(I\) be an original invariant ideal,
let \(\theta_I\) be the actual restriction, and let \(\mathfrak a\)
be a prescribed split Cartan of \(I\), negated by \(\theta_I\).
Fix \(H\in\mathfrak a\) whose centralizer in \(I\) is exactly
\(\mathfrak a\).

**Theorem.** For every \(X\in I\) with \(\theta_I X=-X\), there is
\(k\in K\) such that \(\operatorname{Ad}(p(k))X\in\mathfrak a\).
This original adjoint action preserves \(I\) and commutes with
\(\theta_I\).

**Proof.** Let \(B\) be the original ambient Killing form. Its
restriction to the fixed algebra is negative definite, by the derived-ideal
comparison. The compact variational theorem applied to \(B(H,
\operatorname{Ad}(p(k))X)\) gives \(k\in K\) for which
\([
H,\operatorname{Ad}(p(k))X]=0\). The required exponentials belong to
\(p(K)\), because its actual differential covers the fixed algebra.
The original adjoint action commutes with \(d\theta\), since
\(\theta p=p\). It preserves the ideal by connected adjoint invariance.
Consequently the preceding bracket equation is an equation in the
original ideal \(I\). The prescribed centralizer property of \(H\)
implies \(\operatorname{Ad}(p(k))X\in\mathfrak a\). \(\square\)
