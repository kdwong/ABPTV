---
id: unitary_shimura.complexified_reductive_lie_algebra
title: Complexification of the original reductive Lie algebra
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_lie_central_radical
  - unitary_shimura.semisimple_root_normalization
  - unitary_shimura.compact_cartan_pullback
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedReductiveLieAlgebra
  declarations:
    - Langlands.RealCoveringGroups.hasCentralRadical_complexification
    - Langlands.RealCoveringGroups.hasCentralRadical_complexification_of_fixed_image
verification: {}
---

# Complexification of the original reductive Lie algebra

Let \(\mathfrak u\) be a finite-dimensional real Lie algebra with
central solvable radical, and write
\(\mathfrak u_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\mathfrak u\).

**Proposition.** The complexified algebra has central solvable radical.

**Proof.** Put \(\mathfrak d=[\mathfrak u,\mathfrak u]\). The
Killing form of \(\mathfrak d\) is nondegenerate. Its complexification
is therefore nondegenerate on \(\mathfrak d_{\mathbb C}\).
Scalar extension of the original inclusion identifies this algebra
with the actual derived ideal
\([\mathfrak u_{\mathbb C},\mathfrak u_{\mathbb C}]\).
Thus the latter ideal has trivial solvable radical. The established
derived-ideal criterion implies that the radical of
\(\mathfrak u_{\mathbb C}\) is central. \(\square\)

**Corollary.** The proposition applies to the original compact algebra
represented injectively in the fixed algebra of a semisimple Cartan
pair, with its actual complexification.

**Proof.** The negative ambient Killing pullback gives central radical
over the real numbers. Apply the proposition. \(\square\)
