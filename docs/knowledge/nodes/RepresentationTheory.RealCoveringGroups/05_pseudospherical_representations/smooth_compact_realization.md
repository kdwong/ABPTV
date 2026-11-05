---
id: unitary_shimura.smooth_compact_realization
title: Smooth compact realization of induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_locally_finite
- unitary_shimura.compact_induction_multiplicity_one
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactInductionMultiplicity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinduction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRealization
  declarations:
  - Langlands.RealCoveringGroups.restrictCoinduced
  - Langlands.RealCoveringGroups.restrictCoinduced_injective
  - Langlands.RealCoveringGroups.extendCoinduced
  - Langlands.RealCoveringGroups.restrictCoinduced_extendCoinduced
  - Langlands.RealCoveringGroups.kFiniteVectors
  - Langlands.RealCoveringGroups.smoothFiniteCoinducedSubrepresentation
  - Langlands.RealCoveringGroups.contMDiff_finiteRepresentation_action
  - Langlands.RealCoveringGroups.exists_equiv_smoothFiniteCoinduced_restriction
  - Langlands.RealCoveringGroups.finrank_intertwiningMap_smoothFiniteCoinduced_compact
  - Langlands.RealCoveringGroups.finrank_intertwiningMap_smoothFiniteCoinduced
verification:
  alignment: pending
---

# Smooth compact realization of induction

Let \(G\) be a group, \(B,K\leq G\), and \(M=B\cap K\). Let \(\sigma\)
be a representation of \(B\) on a finite-dimensional complex vector space
\(V\).

**Definition.** The space of equivariant functions for \(\sigma\) consists
of the functions \(F:G\to V\) satisfying \(F(bg)=\sigma(b)F(g)\) for all
\(b\in B\) and \(g\in G\). Its action is right translation. A vector in
a \(K\)-representation is *\(K\)-finite* if it belongs to a
finite-dimensional \(K\)-invariant subspace. If \(G\) is a real Lie group,
the smooth, \(K\)-finite equivariant functions form a \(K\)-subrepresentation.

**Lemma.** Suppose \(G=BK\). Restriction to \(K\) is a \(K\)-equivariant
linear isomorphism onto the space of equivariant functions on \(K\) for
\(\sigma|_M\). For any factorization \(g=bk\), the inverse sends
\(f:K\to V\) to the function with value \(\sigma(b)f(k)\) at \(g\).

**Proof.** The transformation law forces the stated inverse formula.
If \(bk=b'k'\), then \(b^{-1}b'=kk'^{-1}\in M\), so
\(\sigma(b)f(k)=\sigma(b')f(k')\). Thus the formula is independent of
the factors. It satisfies the transformation law, and restriction
recovers \(f\) by using the factors \(1,k\). Restriction commutes with
right translation by \(K\). \(\square\)

**Theorem.** Suppose \(G\) and \(K\) are real Lie groups, the inclusion
\(K\hookrightarrow G\) is smooth, and \(B\) is equipped with a real
manifold structure. Suppose there are smooth maps \(b:G\to B\) and
\(k:G\to K\) with \(g=b(g)k(g)\) for every \(g\in G\). If the inducing
action \((b,v)\mapsto\sigma(b)v\) is smooth, restriction gives an
isomorphism of the spaces of smooth \(K\)-finite equivariant functions.
In particular, if \(\mu\) is a smooth \(K\)-representation on \(V\)
and \(\sigma|_M=\mu|_M\) is irreducible, then \(\mu\) has multiplicity
one in the smooth \(K\)-finite equivariant functions on \(G\).

**Proof.** Restriction preserves smoothness by the inclusion hypothesis.
The extension \(g\mapsto\sigma(b(g))f(k(g))\) is smooth by the
hypotheses on the factor maps and the action. Equivariance of the two
inverse maps preserves \(K\)-finiteness. For the multiplicity assertion,
the orbit functions \(k\mapsto\mu(k)v\) are smooth and span the image
of the \(K\)-equivariant map from \(V\) to functions on \(K\). They are
therefore \(K\)-finite. The
[[node:unitary_shimura.compact_induction_multiplicity_one|multiplicity-one lemma]]
then applies in the compact realization. \(\square\)

For a finite-dimensional representation, smoothness of the inducing
action follows from smoothness of all orbit maps. Indeed, on expanding a
variable vector in a finite real basis, the action is a finite sum of the
orbit maps of the basis vectors multiplied by the corresponding linear
coordinate functions. The hypotheses on the factor maps are the
geometric part of the Iwasawa decomposition. They must be established
for the original real groups and their covers to apply the theorem there.
