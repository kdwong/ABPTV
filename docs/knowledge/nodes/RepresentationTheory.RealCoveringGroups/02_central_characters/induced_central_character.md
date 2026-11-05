---
id: unitary_shimura.induced_central_character
title: "Induction from a genuine central character"
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.central_character_representation
  - unitary_shimura.central_character_existence
  - unitary_shimura.genuine_central_character_uniqueness
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.InducedCentralCharacter
  declarations:
    - Langlands.RealCoveringGroups.nonempty_equiv_ind_central_character
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: "Is the induction statement the exact finite-group specialization needed for Proposition 2.2?"
  verdict: "Yes. For a given genuine irreducible finite-dimensional complex representation, it proves the full induced decomposition with multiplicity equal to its dimension. No analytic induction or Lie-group extension is asserted."
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 2.2 and its proof, p. 706
tags:
  - unitary-shimura
  - abptv
---

# Induction from a genuine central character

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Proposition 2.2](https://doi.org/10.1090/S0894-0347-06-00530-3) and its proof, p. 706. This is the finite-group induction and multiplicity assertion in that proposition. The broader Lie-group case is not claimed by the present finite theorem.

Let \(p:E\twoheadrightarrow G\) be a central double cover of finite groups,
with \(\ker p=\{1,\epsilon\}\), and suppose that \(G\) is abelian.
Let \(\rho:E\to\operatorname{GL}(V)\) be a genuine irreducible
representation on a finite-dimensional complex vector space, with central
character \(\chi:Z(E)\to\mathbb C^\times\). Put
\(d=\dim_{\mathbb C}V\). Then
\[
\operatorname{Ind}_{Z(E)}^E\chi\simeq\rho^{\oplus d}.
\]
Here \(\chi\) denotes its associated one-dimensional representation,
and induction means algebraic induction for finite groups.

**Proof.** The induced representation is isomorphic to the coinduced
representation. Its dimension is \([E:Z(E)]\), by evaluation of coinduced
functions on representatives of the cosets of \(Z(E)\). Every central
element \(z\) acts by \(\chi(z)\). Maschke's theorem and
[[node:unitary_shimura.genuine_central_character_uniqueness|uniqueness for the prescribed central character]]
therefore imply that the induced representation is a direct sum of \(n\)
copies of \(\rho\), for some nonnegative integer \(n\). Comparing dimensions
gives \(nd=[E:Z(E)]=d^2\). Since \(\rho\) is irreducible, \(d>0\),
so \(n=d\). \(\square\)
