---
id: unitary_shimura.central_character_representation
title: "The one-dimensional representation associated to a central character"
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.central_character
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.GroupCentralCharacter
  declarations:
    - Langlands.RealCoveringGroups.centralCharacterRepresentation
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: "Does the associated one-dimensional representation require finiteness or a cover?"
  verdict: "No. It is defined for every complex-valued character of the center of an arbitrary group."
tags:
  - unitary-shimura
  - abptv
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 2.2 and its proof, p. 706
---

# The one-dimensional representation associated to a central character

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Proposition 2.2](https://doi.org/10.1090/S0894-0347-06-00530-3) and its proof, p. 706. The central character is regarded as a one-dimensional representation when forming induction from the center. This entry supplies that standard construction explicitly.

Let $`E`$ be a group and let $`\chi:Z(E)\to\mathbb C^\times`$
be a group homomorphism. The **one-dimensional representation associated
to $`\chi`$** is the representation of $`Z(E)`$ on $`\mathbb C`$ given by

$$
z\cdot a=\chi(z)a
\qquad(z\in Z(E),\space a\in\mathbb C).
$$

The homomorphism property of $`\chi`$ proves the representation identities.
