---
id: unitary_shimura.central_character_representation
title: "The one-dimensional representation associated to a central character"
kind: definition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.central_character
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacter
  declarations:
    - Langlands.RealCoveringGroups.centralCharacterRepresentation
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
tags:
  - unitary-shimura
  - abptv
---

# The one-dimensional representation associated to a central character

Let \(E\) be a group and let \(\chi:Z(E)\to\mathbb C^\times\)
be a group homomorphism. The **one-dimensional representation associated
to \(\chi\)** is the representation of \(Z(E)\) on \(\mathbb C\) given by
\[
z\cdot a=\chi(z)a
\qquad(z\in Z(E),\ a\in\mathbb C).
\]
The homomorphism property of \(\chi\) proves the representation identities.
