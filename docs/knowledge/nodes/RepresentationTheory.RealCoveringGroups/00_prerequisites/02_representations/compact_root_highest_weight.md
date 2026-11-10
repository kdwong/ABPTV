---
id: unitary_shimura.compact_root_highest_weight
title: Actual highest weights for the compact root decomposition
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_fixed_cartan
  - unitary_shimura.compact_cartan_root_spaces
  - unitary_shimura.cartan_root_negation
  - unitary_shimura.finite_representation_irreducibility
  - unitary_shimura.positive_root_highest_weight
  - unitary_shimura.highest_weight_lowering
  - unitary_shimura.root_triangular_decomposition
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootHighestWeight
  declarations:
    - Langlands.RealCoveringGroups.exists_highestWeight_actual_finiteRepresentation_of_fixed_cartan
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Actual highest weights for the compact root decomposition

Let \(K\) be a connected finite-dimensional real Lie group and let
\(\rho\) be a smooth irreducible finite-dimensional complex
representation of \(K\) on \(V\). Let \(\mathfrak g\) be real
semisimple with Cartan involution \(\theta\). Suppose that
\(d:\operatorname{Lie}(K)\to\mathfrak g\) is an injective Lie
homomorphism with image \(\mathfrak g^\theta\). Let
\(\mathfrak b\subseteq\mathfrak g\) be a real Cartan subalgebra
such that \(\mathfrak b\cap\mathfrak g^\theta\) is self-centralizing
in \(\mathfrak g^\theta\), and put
\[
\mathfrak a=(d^{-1}\mathfrak b)_{\mathbb C}.
\]
Suppose that \(H_0\in\mathfrak a\) satisfies
\(\operatorname{Re}\alpha(H_0)\ne0\) for every nonzero
complex-linear functional \(\alpha\) having nonzero adjoint root space.
Define the set of genuine positive roots by
\[
\Delta^+(H_0)=\{\alpha\in\mathfrak a^*:
\mathfrak k_{\mathbb C,\alpha}\ne0,
\ \operatorname{Re}\alpha(H_0)>0\},
\qquad \mathfrak k=\operatorname{Lie}(K).
\]

**Proposition.** For the actual complexified differential of \(\rho\),
there exist \(\lambda\in\mathfrak a^*\) and a nonzero ordinary weight
vector \(v\in V_\lambda\) annihilated by the positive root subalgebra.
For every ordinary weight \(\xi\) of this same representation,
\[
\lambda-\xi\in\sum_{\alpha\in\Delta^+(H_0)}\mathbb Z_{\geq0}\alpha.
\]

**Proof.** The fixed-Cartan theorem makes \(\mathfrak a\) a Cartan,
and the original differentiated representation is irreducible.
The ordinary root-space theorem and the opposite-root theorem apply to
the same injective map \(d\). Regularity gives the constructed
triangular sums. Every negative root space is the space of the negative
of a member of \(\Delta^+(H_0)\), and is an ordinary weight space.
The established highest-vector existence and lowering theorems now give
the claimed vector and weight differences. The positive-root set in
the conclusion contains only functionals with nonzero original root
space. \(\square\)
