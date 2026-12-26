---
id: unitary_shimura.maximal_connected_abelian_one_parameter
title: One-parameter subgroups centralizing a maximal connected abelian subgroup
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.MaximalConnectedAbelian
  declarations:
    - Langlands.RealCoveringGroups.oneParameter_mem_of_maximal_connected_abelian
    - Langlands.RealCoveringGroups.oneParameter_mem_of_maximal_closed_connected_abelian
verification: {}
---

# One-parameter subgroups centralizing a maximal connected abelian subgroup

Let \(G\) be a topological group, and let \(T\subseteq G\) be a
connected abelian subgroup. Let \(\gamma:\mathbb R\to G\) be a
continuous homomorphism from the additive group, so
\(\gamma(0)=1\) and \(\gamma(s+t)=\gamma(s)\gamma(t)\).

**Proposition.** Suppose \(T\) is maximal among connected abelian
subgroups of \(G\). If every \(\gamma(t)\) centralizes \(T\), then
\(\gamma(\mathbb R)\subseteq T\).

**Proof.** The multiplication map
\(T\times\mathbb R\to G\), \((u,t)\mapsto u\gamma(t)\), is a
continuous homomorphism because the two factors commute. Its image is
a connected abelian subgroup containing \(T\) and
\(\gamma(\mathbb R)\). Maximality makes this image equal to \(T\).
\(\square\)

**Corollary.** If \(G\) is Hausdorff, the same assertion holds when
\(T\) is maximal among closed connected abelian subgroups.

**Proof.** The topological closure of any connected abelian subgroup
containing \(T\) is a closed connected abelian subgroup. Maximality
therefore implies maximality among all connected abelian subgroups.
Apply the proposition. \(\square\)
