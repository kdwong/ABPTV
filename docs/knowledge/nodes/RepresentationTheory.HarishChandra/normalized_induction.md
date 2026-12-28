---
id: harish_chandra.normalized_induction
title: Ordinary normalized parabolic induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.inclusion
  - Langlands.HarishChandra.Parabolic.halfTrace
  - Langlands.HarishChandra.Parabolic.action
  - Langlands.HarishChandra.Parabolic.induction
  - Langlands.HarishChandra.Parabolic.irreducible
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary normalized parabolic induction

**Definition.** Fix a morphism of Harish-Chandra pairs
\((\mathfrak p,H)\to(\mathfrak g,K)\) and a surjection of Lie algebras
\(r:\mathfrak p\to\mathfrak l\) compatible with the \(H\)-actions. In
ordinary parabolic induction \(\mathfrak l\) is the Levi quotient,
\(\mathfrak n=\ker r\) is the nilradical and \(H=K\cap L\).
For a character \(\nu\) of \(\mathfrak l\) trivial on the compact
Lie algebra, set
\[
 \rho_P(Y)=\tfrac12\operatorname{tr}(\operatorname{ad}(Y)|_{\mathfrak n}).
\]
Let \((E,\tau,d)\) be the inducing Levi module. The normalized induction
\(I_P(E,\nu)\) is [[node:harish_chandra.pair_induction|right adjoint induction]]
from the module with group action \(\tau\) and Lie action
\[
 Y\longmapsto d(rY)+(\nu(rY)+\rho_P(Y))1_E.
\]
This formula uses right translation. For a Langlands standard module
\(E\) is irreducible tempered and \(\operatorname{Re}\nu\) is strictly
positive on the coroots outside the Levi.

**Proposition.** The half trace is a Lie character. For every character
\(\nu\) and surjective \(r\), irreducibility of the Levi module implies
irreducibility of the twisted inducing module, including infinite-dimensional
Levi modules.

**Proof.** The trace of a commutator is zero. Hence the scalar term
vanishes on brackets and does not change commutators of endomorphisms.
A subspace stable under the twisted action is stable under \(d(rY)\)
by subtraction. Since \(r\) is onto, the subspace is stable under
\(d(\mathfrak l)\) and the group action is unchanged. \(\square\)
