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

Let \(\phi:B\to P\) and \(\psi:P\to G\) be group homomorphisms, and let
\(\sigma\) be a representation of \(B\) on a complex vector space \(V\).
For a homomorphism \(j:H\to Q\), coinduction of a representation \(\tau\)
of \(H\) consists of functions satisfying \(f(j(h)q)=\tau(h)f(q)\), with
the action of \(Q\) given by right translation.

**Proposition.** Evaluation at the identity of \(P\) gives an isomorphism
from iterated coinduction along \(\phi\) and \(\psi\) to coinduction along
\(\psi\circ\phi\). If \(G\) and \(P\) are smooth manifolds with smooth
multiplication on \(G\), \(\psi\) is smooth, and \(V\) is normed, the
image of \(F\) is smooth if and only if \((p,g)\mapsto F(g)(p)\) is smooth.
The isomorphism preserves finite-dimensionality of the span of each orbit
under any specified subgroup of \(G\).

**Proof.** Write \(f(g)=F(g)(1)\). Equivariance under \(P\) gives
\(f(\psi(p)g)=F(g)(p)\). Equivariance under \(B\) of each function
\(F(g)\) then gives \(f(\psi(\phi(b))g)=\sigma(b)f(g)\). Conversely, for
such an \(f\) the formula \(F(g)(p)=f(\psi(p)g)\) satisfies both
equivariance equations. These assignments are inverse, linear, and commute
with right translations. The latter formula gives joint smoothness by
composition with multiplication, and the restriction to \(p=1\) gives the
converse. An intertwining isomorphism maps each orbit span isomorphically
to the corresponding orbit span. \(\square\)

This comparison is on equivariant functions. The modular characters and
the comparison of distinguished irreducible subquotients are separate.
