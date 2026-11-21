---
id: unitary_shimura.smooth_locally_finite_differential
title: Differentiation of Smooth Locally Finite Representations
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.smooth_locally_finite_part
  - unitary_shimura.compact_representation_differential
  - unitary_shimura.finite_representation_lie_differential
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteDifferential
  declarations:
    - Langlands.RealCoveringGroups.smoothLocallyFiniteDifferential
    - Langlands.RealCoveringGroups.smoothLocallyFiniteDifferential_apply_of_mem
    - Langlands.RealCoveringGroups.smoothLocallyFiniteDifferential_natural_of_finite
    - Langlands.RealCoveringGroups.smoothLocallyFiniteDifferential_natural
    - Langlands.RealCoveringGroups.smoothLocallyFiniteLieAction
    - Langlands.RealCoveringGroups.smoothLocallyFiniteDifferential_comp_hom
    - Langlands.RealCoveringGroups.smoothLocallyFiniteDifferential_adjoint
---

# Differentiation of Smooth Locally Finite Representations

Let \(\rho\) be a [[node:unitary_shimura.smooth_locally_finite|smooth locally finite]]
representation of a finite-dimensional real Lie group \(K\) on a
complex vector space \(V\). Put \(\mathfrak k=\operatorname{Lie}(K)\).

**Proposition.** There is a unique real Lie-algebra homomorphism
\[
d\rho:\mathfrak k\longrightarrow\operatorname{End}_{\mathbb C}(V)
\]
whose restriction to every finite-dimensional smooth \(K\)-invariant
subspace is the differential of the action on that subspace.
Differentiation commutes with intertwiners. For a smooth homomorphism
\(i:C\to K\), one has \(d(\rho\circ i)=d\rho\circ di\). In particular,
for \(k\in K\) and \(X\in\mathfrak k\),
\[
\rho(k)d\rho(X)=d\rho(\operatorname{Ad}(k)X)\rho(k).
\]

**Proof.** For \(v\in V\), choose a finite-dimensional smooth
\(K\)-invariant subspace \(S\) containing \(v\). Define \(d\rho(X)v\)
by differentiating the orbit of \(v\) in \(S\). If \(T\) is another
such subspace, the differentials computed in \(S\) and \(T\) agree
in \(S+T\) by naturality of the finite-dimensional differential.
This proves independence of the subspace and uniqueness. The sum
of two such subspaces proves additivity in \(v\). Linearity in
\(X\) and compatibility with the Lie bracket reduce to the
corresponding finite-dimensional identities.

An intertwiner maps \(S\) to a smooth finite-dimensional invariant
subspace. Applying finite-dimensional naturality to this map proves
naturality on \(V\). The chain rule on \(S\) proves the formula for
restriction along \(i\). The final equality follows by applying
the two naturality assertions to \(\rho(k)\) as an intertwiner
from \(\rho\) to the pullback of \(\rho\) by conjugation by \(k\).
\(\square\)
