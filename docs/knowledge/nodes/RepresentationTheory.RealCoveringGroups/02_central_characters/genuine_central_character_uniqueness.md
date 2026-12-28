---
id: unitary_shimura.genuine_central_character_uniqueness
title: "Uniqueness and dimension for a genuine irreducible central character"
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.central_character
  - unitary_shimura.genuine_character_support
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.Semisimplicity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCentralCharacter
  declarations:
    - Langlands.RealCoveringGroups.genuine_central_character_spec
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: "Are the finite-group scope and the assumptions on the two representations explicit?"
  verdict: "Yes. Both given representations are irreducible and finite-dimensional over the complex numbers. Only the first is assumed genuine; the common central character suffices. Existence and the Lie-group extension are separate assertions."
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 2.2 and its proof, p. 706
tags:
  - unitary-shimura
  - abptv
---

# Uniqueness and dimension for a genuine irreducible central character

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Proposition 2.2](https://doi.org/10.1090/S0894-0347-06-00530-3) and its proof, p. 706. This entry proves uniqueness and the dimension formula in the finite-group specialization, using the character-support argument and finite representation theory.

Let \(p:E\twoheadrightarrow G\) be a central double cover of finite groups,
with \(\ker p=\{1,\epsilon\}\), and suppose that \(G\) is abelian.
Let \(\rho:E\to\operatorname{GL}(V)\) and
\(\sigma:E\to\operatorname{GL}(W)\) be irreducible representations on
finite-dimensional complex vector spaces. Suppose that \(\rho\) is genuine,
meaning \(\rho(\epsilon)=-\operatorname{id}_V\), and that both
representations have [[node:unitary_shimura.central_character|central character]]
\(\chi:Z(E)\to\mathbb C^\times\). Then:

1. There exists an isomorphism of representations \(\rho\simeq\sigma\).
2. \((\dim_{\mathbb C}V)^2=[E:Z(E)]\).

**Proof.** Put \(d=\dim_{\mathbb C}V\) and \(e=\dim_{\mathbb C}W\).
Irreducibility implies \(d,e>0\). On the center, the two characters are
\(d\chi\) and \(e\chi\), respectively. The character of \(\rho\)
[[node:unitary_shimura.genuine_character_support|vanishes outside the center]].
Consequently,
\[
\frac1{|E|}\sum_{g\in E}\theta_\rho(g)\theta_\sigma(g^{-1})
=\frac{|Z(E)|de}{|E|}\ne0.
\]
The orthogonality relations for irreducible characters therefore imply
\(\rho\simeq\sigma\). Applying the same identity with \(\sigma=\rho\)
gives \(|Z(E)|d^2=|E|\), proving the second assertion. \(\square\)

This theorem assumes that the representations exist. Existence and the
decomposition of the representation induced from \(\chi\) are separate assertions
of the finite case of [ABPTV, Proposition 2.2](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 706.
