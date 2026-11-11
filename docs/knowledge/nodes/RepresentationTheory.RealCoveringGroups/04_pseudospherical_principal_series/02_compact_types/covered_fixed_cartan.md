---
id: unitary_shimura.covered_fixed_cartan
title: The fixed part of the original Cartan under the covering differential
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.cartan_fixed_differential
  - unitary_shimura.one_parameter_subgroups
  - unitary_shimura.covering_subgroups
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredFixedCartan
  declarations:
    - Langlands.RealCoveringGroups.exists_lieEquiv_comap_fixedPart_of_cover
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The fixed part of the original Cartan under the covering differential

Let \(p:\widetilde G\to G\) be the original central double cover of a
finite-dimensional real Lie group. Let \(\theta\) be a smooth
automorphism with smooth inverse, and put
\[
K=G^\theta,\qquad \widetilde K=p^{-1}(K).
\]
Equip \(\widetilde K\) with its inherited topology and a
finite-dimensional Lie structure for which the actual map
\(f=p|_{\widetilde K}:\widetilde K\to G\) is smooth. Write
\(d=df_1\) and \(\vartheta=d\theta_1\). Let
\(\mathfrak b\subseteq\operatorname{Lie}(G)\) be a real Lie subalgebra.

**Proposition.** The actual differential induces a Lie algebra
isomorphism
\[
e:d^{-1}(\mathfrak b)\xrightarrow{\ \sim\ }
\mathfrak b\cap\operatorname{Lie}(G)^\vartheta,
\qquad e(X)=dX.
\]
In particular, when \(\mathfrak b\) is the prescribed fundamental
Cartan, the represented inverse-image algebra is identified with its
actual fixed part.

**Proof.** The original map \(f\) has
[[node:unitary_shimura.covering_subgroups|finite kernel]], so its
[[node:unitary_shimura.one_parameter_subgroups|differential is injective]].
The [[node:unitary_shimura.cartan_fixed_differential|fixed-subgroup differential theorem]]
gives
\[
\operatorname{im}d=\operatorname{Lie}(G)^\vartheta.
\]
Thus the restriction of \(d\) to \(d^{-1}(\mathfrak b)\) takes values
in \(\mathfrak b\cap\operatorname{Lie}(G)^\vartheta\) and is injective.
For \(Y\) in this intersection, the range equality supplies \(X\)
with \(dX=Y\). Since \(Y\in\mathfrak b\), this \(X\) belongs to
\(d^{-1}(\mathfrak b)\). The restriction is therefore surjective.
It preserves brackets and scalar multiplication because it is the
restriction of the actual differential Lie homomorphism. \(\square\)
