---
id: unitary_shimura.cartan_weight_conjugacy
title: Actual Cartan weights under normalizer conjugation
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.adjoint_differential_spectra
  - unitary_shimura.differentiated_finite_representation
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanWeightConjugacy
  declarations:
    - Langlands.RealCoveringGroups.weightSpace_map_complexified_lieAdjoint
    - Langlands.RealCoveringGroups.weightSpace_ne_bot_comp_normalizer_iff
    - Langlands.RealCoveringGroups.exists_weight_evaluation_eq_of_lieAdjoint
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Actual Cartan weights under normalizer conjugation

Let \(K\) be a finite-dimensional real Lie group and let \(\rho\) be
a smooth finite-dimensional complex representation on \(V\). Let
\(\mathfrak a\subseteq\operatorname{Lie}(K)_{\mathbb C}\) be a
complex Lie subalgebra. For \(\xi\in\mathfrak a^*\), define
\[
V_\xi=\{v\in V:d\rho(H)v=\xi(H)v\text{ for every }H\in\mathfrak a\}.
\]
Suppose that \(g\in K\) satisfies
\(\operatorname{Ad}(g)\mathfrak a=\mathfrak a\), and write
\(e=\operatorname{Ad}(g)|_{\mathfrak a}\).

**Proposition.** For every \(\xi\in\mathfrak a^*\),
\[
\rho(g)V_\xi=V_{\xi\circ e^{-1}}.
\]
In particular, the ordinary weight set is preserved by
\(\xi\mapsto\xi\circ e^{-1}\). For every ordinary weight \(\xi\)
and \(H\in\mathfrak a\), the ordinary weight
\(\nu=\xi\circ e^{-1}\) satisfies \(\nu(eH)=\xi(H)\).

**Proof.** The actual differentiated adjoint identity gives
\[
d\rho(eH)\rho(g)v=\rho(g)d\rho(H)v.
\]
For \(v\in V_\xi\), replace \(H\) by \(e^{-1}H\) to obtain
\(\rho(g)v\in V_{\xi\circ e^{-1}}\). Conversely, if
\(w\in V_{\xi\circ e^{-1}}\), the same identity, applied to
\(\rho(g^{-1})w\), gives \(\rho(g^{-1})w\in V_\xi\).
Since \(\rho(g)\) is invertible, this proves the equality and all
the stated consequences. \(\square\)
