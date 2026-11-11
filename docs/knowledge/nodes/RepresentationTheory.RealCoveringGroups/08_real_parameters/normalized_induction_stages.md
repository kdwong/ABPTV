---
id: unitary_shimura.normalized_induction_stages
title: The Normalizing Character in Induction in Stages
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.coinduced_transitivity
- unitary_shimura.normalized_principal_series
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages
  declarations:
  - Langlands.RealCoveringGroups.scalarCharacterTwist
  - Langlands.RealCoveringGroups.coinducedTwistedTransitivity
  - Langlands.RealCoveringGroups.coinducedTwistedTransitivity_apply
  - Langlands.RealCoveringGroups.splitExponentialCharacter
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation_union
  - Langlands.RealCoveringGroups.normalizedInductionStages
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 8, normalized induction in stages before equation (8.2)
---

# The Normalizing Character in Induction in Stages

Let \(\phi:B\to P\) and \(\psi:P\to G\) be group homomorphisms. Let
\(\chi:P\to\mathbb C^\times\) be a character, and let \(\sigma\) be a
representation of \(B\). The twist of a representation by a character
multiplies each operator by the corresponding character value.

**Proposition.** On equivariant functions, induction from \(B\) to \(P\),
followed by twisting by \(\chi\) and induction to \(G\), is isomorphic to
induction from \(B\) to \(G\) of \(\sigma\) twisted by \(\chi\circ\phi\).

**Proof.** For an iterated equivariant function \(F\), put \(f(g)=F(g)(1)\).
The intermediate equivariance gives
\[f(\psi(p)g)=\chi(p)F(g)(p).\]
In particular, for \(p=\phi(b)\), the inner equivariance gives
\(f(\psi(\phi(b))g)=\chi(\phi(b))\sigma(b)f(g)\). Conversely,
\(F(g)(p)=\chi(p)^{-1}f(\psi(p)g)\) satisfies the two equivariance laws.
The assignments are linear inverses and intertwine right translation.
\(\square\)

**Corollary.** Suppose the original split logarithm on \(B\) is the
restriction along \(\phi\) of a homomorphism \(\ell:P\to\mathfrak a\),
with \(\mathfrak a\) written additively. Write the given positive roots as
a disjoint union \(S\sqcup T\), with \(S\) the positive Levi roots and
\(T\) the positive roots of the unipotent radical. Put
\(\rho_T=\tfrac12\sum_{\alpha\in T}\alpha\). The normalized inducing
representation for \(S\sqcup T\) is the normalized inducing representation
for \(S\) twisted by the restriction of \(p\mapsto e^{\rho_T(\ell(p))}\).
The preceding proposition gives induction in stages with this intermediate
normalizing character.

**Proof.** The half-sum over a disjoint union is the sum of the half-sums.
The equality follows from the exponential addition law. \(\square\)

The split logarithm and the partition of roots are supplied. Identifying
the character with the parabolic modular factor on the original groups,
and the comparison on distinguished subquotients, are separate assertions.
