---
id: unitary_shimura.finite_representation_lie_differential
title: Lie brackets and the actual finite-dimensional representation differential
kind: proposition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_representation_differential
  - unitary_shimura.finite_representation_graph_integration
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationLieDifferential
  declarations:
    - Langlands.RealCoveringGroups.finiteRepresentationDifferential_map_lie
    - Langlands.RealCoveringGroups.complexifiedFiniteRepresentationDifferential_map_lie
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Lie brackets and the actual finite-dimensional representation differential

Let \(K\) be a finite-dimensional real Lie group and let \(\rho\) be a
smooth representation on a finite-dimensional complex vector space
\(V\). Write \(d\rho\) for the
[[node:unitary_shimura.compact_representation_differential|actual orbit differential]].
The Lie bracket on \(\operatorname{End}_{\mathbb C}(V)\) is the commutator
\([S,T]=S\circ T-T\circ S\).

**Proposition.** For all \(X,Y\in\operatorname{Lie}(K)\),
\[
d\rho([X,Y])=[d\rho(X),d\rho(Y)].
\]
The complex-linear extension of \(d\rho\) also preserves the Lie
bracket on \(\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(K)\).

**Proof.** Choose a complex basis of \(V\). The given representation
then determines a homomorphism to the group of invertible complex
endomorphisms of its coordinate space. Each matrix entry is a coordinate
of the orbit map of a basis vector, so this homomorphism is smooth.
The differential of a smooth homomorphism of Lie groups preserves the
Lie bracket. The
[[node:unitary_shimura.finite_representation_graph_integration|orbit differential comparison]]
identifies this differential, evaluated on a vector, with the original
orbit differential. Transport the bracket identity through the chosen
linear isomorphism. For the complex-linear extension, the same identity
on pure tensors follows from
\([a\otimes X,b\otimes Y]=ab\otimes[X,Y]\) and complex bilinearity of
the commutator. Additivity extends it to arbitrary tensors. This proves
the assertion. \(\square\)
