---
id: unitary_shimura.central_character_existence
title: "Existence of an irreducible representation with a prescribed central character"
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.central_character
  - unitary_shimura.central_character_representation
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterExistence
  declarations:
    - Langlands.RealCoveringGroups.exists_irreducible_has_central_character
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: "Does existence require an abelian quotient, a double cover, or a genuine character?"
  verdict: "No. The checked theorem applies to every finite group and every complex-valued character of its center, with no further group-theoretic assumptions."
tags:
  - unitary-shimura
  - abptv
---

# Existence of an irreducible representation with a prescribed central character

Let \(E\) be a finite group and let \(\chi:Z(E)\to\mathbb C^\times\)
be a group homomorphism. There exists an irreducible representation of \(E\)
on a finite-dimensional complex vector space with
[[node:unitary_shimura.central_character|central character]] \(\chi\).

**Proof.** Consider the vector space of functions \(f:E\to\mathbb C\)
satisfying \(f(zx)=\chi(z)f(x)\) for all \(z\in Z(E)\) and \(x\in E\).
Right translation defines a representation of \(E\) on this space.
The space is finite-dimensional and contains a nonzero function supported on
\(Z(E)\), namely the function equal to \(\chi\) on \(Z(E)\) and zero elsewhere.
For \(z\in Z(E)\), centrality gives
\[
(\rho(z)f)(x)=f(xz)=f(zx)=\chi(z)f(x).
\]
By Maschke's theorem, this nonzero representation contains an irreducible
subrepresentation. The same scalar-action identity holds on that
subrepresentation. \(\square\)
