---
id: unitary_shimura.compact_normalizer_ambient_cartan
title: Ambient Cartan preservation by the original compact normalizer
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.fundamental_cartan_normalizer
  - unitary_shimura.covered_fixed_cartan
  - unitary_shimura.compact_cartan_pullback
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactNormalizerAmbient
  declarations:
    - Langlands.RealCoveringGroups.ambientCartan_preserved_of_preimage_compactCartan_normalizes
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ambient Cartan preservation by the original compact normalizer

Let \(G\) be a finite-dimensional real Lie group with semisimple Lie
algebra \(\mathfrak g\). Let \(\theta\) be a smooth group
automorphism whose differential is a Cartan involution. Let
\(p:\widetilde G\to G\) be a central double cover and put
\(\widetilde K=p^{-1}(G^\theta)\), with its original Lie group
structure and smooth projection \(f:\widetilde K\to G\).
Write \(d=df_1\), and use \(\theta\) also for its Lie algebra
differential. Let \(\mathfrak b\) be a real Cartan such that
\(\mathfrak b\cap\mathfrak g^\theta\) is self-centralizing in
\(\mathfrak g^\theta\), and put
\(\mathfrak a=d^{-1}\mathfrak b\).

**Proposition.** Suppose \(k\in\widetilde K\) and
\(\operatorname{Ad}(k)\mathfrak a_{\mathbb C}
=\mathfrak a_{\mathbb C}\). Then
\[
\operatorname{Ad}(f(k))\mathfrak b=\mathfrak b,
\qquad
\operatorname{Ad}(f(k))\mathfrak b_{\mathbb C}=\mathfrak b_{\mathbb C}.
\]
The latter complex adjoint action commutes with the complexified
Cartan involution.

**Proof.** The real-part characterization of a complexified real
subalgebra shows that \(\operatorname{Ad}(k)\mathfrak a
\subseteq\mathfrak a\). Equality follows from equality of dimensions.
The original covering differential has image exactly
\(\mathfrak g^\theta\). Consequently
\(d\mathfrak a=\mathfrak b\cap\mathfrak g^\theta\).
The actual adjoint differential identity
\[
d\operatorname{Ad}(k)X=\operatorname{Ad}(f(k))dX
\]
shows that \(\operatorname{Ad}(f(k))\) preserves this fixed part.
Equality again follows from equality of dimensions. The
fundamental-Cartan normalizer theorem proves preservation of
\(\mathfrak b\); complexification proves the second equality.
Finally \(\theta(f(k))=f(k)\). Differentiating conjugation by this
same element gives commutation with the Cartan involution.
\(\square\)
