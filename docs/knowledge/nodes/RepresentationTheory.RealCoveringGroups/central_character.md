---
id: unitary_shimura.central_character
title: "Central character of a complex representation"
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacter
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
---

# Central character of a complex representation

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
