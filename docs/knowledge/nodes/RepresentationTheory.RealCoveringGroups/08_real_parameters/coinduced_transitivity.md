---
id: unitary_shimura.coinduced_transitivity
title: Transitivity on Equivariant Functions
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_compact_realization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedTransitivity
  declarations:
  - Langlands.RealCoveringGroups.coinducedTransitivity
  - Langlands.RealCoveringGroups.coinducedTransitivity_apply
  - Langlands.RealCoveringGroups.coinducedTransitivity_eval
  - Langlands.RealCoveringGroups.contMDiff_coinducedTransitivity_iff
  - Langlands.RealCoveringGroups.mem_kFiniteVectors_coinducedTransitivity_iff
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 8, induction in stages before equation (8.2)
---

# Transitivity on Equivariant Functions

For a group homomorphism $j:H\to Q$ and a complex $H$-representation $V$, let $I_j(V)$ denote the
functions $f:Q\to V$ satisfying $f(j(h)q)=h\cdot f(q)$, with $Q$ acting by right translation.

**Proposition.** For group homomorphisms $\phi:B\to P$ and $\psi:P\to G$, and every complex
$B$-representation $V$, there is a $G$-isomorphism
$$
I_\psi(I_\phi(V))\simeq I_{\psi\circ\phi}(V),\qquad F\longmapsto (g\longmapsto F(g)(1)).
$$
It preserves finite-dimensional orbit spans under every subgroup of $G$. If $P$ and $G$ are smooth
manifolds, multiplication on $G$ and $\psi$ are smooth, and $V$ is normed, the image is smooth
precisely when $(p,g)\mapsto F(g)(p)$ is smooth.

**Proof.** Outer equivariance forces $F(g)(p)=F(\psi(p)g)(1)$. Conversely, for $f\in
I_{\psi\circ\phi}(V)$, setting $F(g)(p)=f(\psi(p)g)$ gives inner equivariance by that of $f$ and
outer equivariance by associativity. The formulas are inverse, linear, and commute with
translations, hence identify the orbit spans. Joint smoothness follows by composition with
$(p,g)\mapsto\psi(p)g$, and smoothness of $f$ follows by restriction to $p=1$. $\square$
