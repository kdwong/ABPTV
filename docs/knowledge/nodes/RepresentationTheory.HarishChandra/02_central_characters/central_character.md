---
id: unitary_shimura.central_character
title: "Central character of a complex representation"
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.GroupCentralCharacter
  declarations:
    - Langlands.RealCoveringGroups.HasCentralCharacter
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: "Is the scalar-action definition stated for arbitrary complex representations?"
  verdict: "Yes. The group and complex vector space are arbitrary; neither irreducibility nor finite dimension is required. Complex coefficients are the deliberate scope of ABPTV."
tags:
  - unitary-shimura
  - abptv
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 2.2 and its proof, p. 706
---

# Central character of a complex representation

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Proposition 2.2](https://doi.org/10.1090/S0894-0347-06-00530-3) and its proof, p. 706. The scalar action of the center is the central character used in that proposition. This entry states the standard definition explicitly; ABPTV does not give it a separate definition number.

Let \(E\) be a group, let \(V\) be a complex vector space, and let
\(\rho:E\to\operatorname{GL}(V)\) be a representation. Write
\(Z(E)\) for the center of \(E\). Let
\(\chi:Z(E)\to\mathbb C^\times\) be a group homomorphism.
The representation \(\rho\) **has central character \(\chi\)** if
\[
\rho(z)v=\chi(z)v
\qquad\text{for every }z\in Z(E)\text{ and every }v\in V.
\]
This definition does not require irreducibility or finite dimension.
