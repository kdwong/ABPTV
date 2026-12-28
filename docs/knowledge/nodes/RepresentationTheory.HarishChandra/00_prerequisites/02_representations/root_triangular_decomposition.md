---
id: unitary_shimura.root_triangular_decomposition
title: Triangular sums from a Cartan and a regular element
kind: proposition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.positive_root_subalgebras
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition
  declarations:
    - Langlands.RealCoveringGroups.negative_sup_nonnegative_rootSubalgebra_eq_top
    - Langlands.RealCoveringGroups.nonnegative_rootSubalgebra_eq_cartan_sup_positive
    - Langlands.RealCoveringGroups.isCompl_positive_nonpositive_rootSubalgebra
    - Langlands.RealCoveringGroups.isCompl_positive_cartan_sup_negative_rootSubalgebra
    - Langlands.RealCoveringGroups.disjoint_cartan_positive_rootSubalgebra
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Triangular sums from a Cartan and a regular element

Let \(\mathfrak l\) be a finite-dimensional complex Lie algebra, and
let \(\mathfrak h\) be a Cartan subalgebra. Use the
[[node:unitary_shimura.positive_root_subalgebras|positive and nonnegative root subalgebras]].
Call \(H_0\in\mathfrak h\) regular for real root evaluation if
\(\operatorname{Re}\alpha(H_0)\ne0\) for every nonzero root
\(\alpha\), where a root means a nonzero linear functional with
nonzero generalized adjoint weight space.

**Proposition.** For every \(H_0\in\mathfrak h\), one has
\[
\mathfrak l=\mathfrak n_+(-H_0)+\mathfrak b(H_0).
\]
If \(H_0\) is regular for real root evaluation, then also
\[
\mathfrak b(H_0)=\mathfrak h+\mathfrak n_+(H_0).
\]
The first assertion only requires \(\mathfrak h\) to be nilpotent.
For every \(H_0\), the first sum is direct. If \(H_0\) is regular for
real root evaluation, then
\[
\mathfrak l=\mathfrak n_+(H_0)\oplus\mathfrak h\oplus\mathfrak n_+(-H_0).
\]

**Proof.** The generalized adjoint weight spaces span
\(\mathfrak l\), and their weights are complex-linear. For each
such weight \(\alpha\), either
\(\operatorname{Re}\alpha(H_0)<0\), in which case its root space
belongs to \(\mathfrak n_+(-H_0)\), or
\(\operatorname{Re}\alpha(H_0)\ge0\), in which case its root space
belongs to \(\mathfrak b(H_0)\). This proves the first equality.

Suppose that \(H_0\) is regular for real root evaluation. A nonzero
root space appearing in \(\mathfrak b(H_0)\) either has positive
real evaluation, and belongs to \(\mathfrak n_+(H_0)\), or has
zero evaluation. In the latter case regularity makes its weight zero.
The generalized zero-root space of a Cartan is exactly
\(\mathfrak h\). This proves the inclusion in
\(\mathfrak h+\mathfrak n_+(H_0)\). Both summands belong to
\(\mathfrak b(H_0)\), proving the reverse inclusion.

The generalized adjoint weight spaces are independent. The conditions
\(\operatorname{Re}\alpha(H_0)<0\) and
\(\operatorname{Re}\alpha(H_0)\ge0\) select disjoint sets of weights.
Their sums therefore have zero intersection, proving that the first sum
is direct. The zero weight space \(\mathfrak h\) likewise has zero
intersection with either strictly positive or strictly negative root sum.
Apply the first assertion to \(-H_0\) and the second assertion to
\(-H_0\). The resulting decompositions give the displayed direct sum.
\(\square\)
