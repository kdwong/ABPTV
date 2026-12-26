---
id: unitary_shimura.actual_compact_cartan_normalizer
title: The actual compact Cartan normalizer
kind: definition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.cartan_normalizer_action
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualCompactCartanNormalizer
  declarations:
    - Langlands.RealCoveringGroups.compactCartanNormalizer
    - Langlands.RealCoveringGroups.compactCartanNormalizer_preserves
verification: {}
---

# The actual compact Cartan normalizer

Let \(K\) be a finite-dimensional real Lie group and let
\(\mathfrak a\subseteq\operatorname{Lie}(K)_{\mathbb C}\) be
a complex Lie subalgebra.

**Definition.** The normalizer of \(\mathfrak a\) in \(K\) is
\[
N_K(\mathfrak a)=\{k\in K:\operatorname{Ad}(k)\mathfrak a=\mathfrak a\}.
\]
The adjoint action is the actual complexification of differentiation
of conjugation in the original group.

**Proposition.** This set is a subgroup, and its restricted adjoint
action is the existing normalizer action on \(\mathfrak a\).

**Proof.** The adjoint action of the identity is the identity, and
\(\operatorname{Ad}(gh)=\operatorname{Ad}(g)\operatorname{Ad}(h)\).
Preservation of a subalgebra is closed under composition and inverse.
The restricted action is obtained by restricting these same original
Lie automorphisms. \(\square\)
