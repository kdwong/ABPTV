---
id: unitary_shimura.compact_induction_multiplicity_one
title: Multiplicity one in the compact realization
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionMultiplicity
  declarations:
  - Langlands.RealCoveringGroups.finrank_intertwiningMap_coind_subrepresentation
verification:
  alignment: pending
---

# Multiplicity one in the compact realization

**Lemma.** Let \(M\leq K\), and let \(\mu\) be a finite-dimensional complex
representation of \(K\) on \(V\) whose restriction to \(M\) is irreducible.
Let \(W\) be a \(K\)-invariant subspace of
\[
\{f:K\to V\mid f(mk)=\mu(m)f(k)\text{ for all }m\in M,\ k\in K\}
\]
with the right translation action. Suppose that \(W\) contains every function
\(k\mapsto\mu(k)v\), where \(v\in V\). Then
\(\dim_{\mathbb C}\operatorname{Hom}_K(V,W)=1\).

**Proof.** Evaluation at the identity gives an injective linear map
\[
\operatorname{Hom}_K(V,W)\longrightarrow\operatorname{End}_M(V),\qquad
F\longmapsto (v\longmapsto F(v)(1)).
\]
Indeed, equivariance gives \(F(v)(k)=F(\mu(k)v)(1)\), and the transformation
law at \(m\in M\) proves that evaluation intertwines the \(M\)-actions.
By hypothesis, \(v\mapsto(k\mapsto\mu(k)v)\) defines a \(K\)-intertwining map
whose evaluation is the identity. Schur's lemma gives
\(\operatorname{End}_M(V)=\mathbb C\,\operatorname{id}_V\), so evaluation is
an isomorphism. \(\square\)
