---
id: unitary_shimura.positive_root_subalgebras
title: Positive and nonnegative root subalgebras
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition
  declarations:
    - Langlands.RealCoveringGroups.positiveRootSubalgebra
    - Langlands.RealCoveringGroups.nonnegativeRootSubalgebra
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Positive and nonnegative root subalgebras

Let \(\mathfrak l\) be a complex Lie algebra and let
\(\mathfrak h\subseteq\mathfrak l\) be a nilpotent Lie subalgebra.
For \(\alpha\in\mathfrak h^*\), let
\(\mathfrak l_\alpha\) be the simultaneous generalized weight space
of the adjoint action of \(\mathfrak h\). Explicitly,
\[
\mathfrak l_\alpha=
\{X\in\mathfrak l:\text{for every }H\in\mathfrak h
\text{ there is }n\ge0\text{ with }
(\operatorname{ad}H-\alpha(H)\operatorname{id})^nX=0\}.
\]
These are the existing Cartan root spaces; no assertion that ordinary
adjoint weight spaces span is used.

**Definition.** For \(H_0\in\mathfrak h\), define
\[
\mathfrak n_+(H_0)=
\sum_{\operatorname{Re}\alpha(H_0)>0}\mathfrak l_\alpha,
\qquad
\mathfrak b(H_0)=
\sum_{\operatorname{Re}\alpha(H_0)\ge0}\mathfrak l_\alpha.
\]
Both sums range over \(\alpha\in\mathfrak h^*\). The negative
root subalgebra is \(\mathfrak n_+(-H_0)\).

The generalized root-space product satisfies
\([\mathfrak l_\alpha,\mathfrak l_\beta]
\subseteq\mathfrak l_{\alpha+\beta}\). Positivity and nonnegativity
are preserved under addition, so the displayed vector subspaces
are Lie subalgebras.
