---
id: root_data.embedded_base_cartan_element
title: A positive Cartan element for an embedded root space
kind: proposition
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.positive_cartan_element_of_base
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.EmbeddedBaseCartanElement
  declarations:
    - Langlands.RootData.exists_cartan_element_embedded_root_eq_height
verification: {}
---

# A positive Cartan element for an embedded root space

Let \(\mathfrak h\) be a finite-dimensional complex vector space,
let \(P\) be a root pairing with root space \(M\), and let
\(j:M\hookrightarrow\mathfrak h^*\) be an injective complex linear
map. Fix a base \(\Delta\) of \(P\), and write
\(\operatorname{ht}_\Delta\) for the sum of the integer simple-root
coefficients.

**Proposition.** There exists \(H_0\in\mathfrak h\) such that
\[
(j\alpha)(H_0)=\operatorname{ht}_\Delta(\alpha)
\qquad\text{for every root }\alpha.
\]
All these values are real and nonzero, and they are positive exactly
for the roots positive relative to the prescribed base.

**Proof.** Injectivity of \(j\) preserves independence of the simple
roots. Extend their assigned value one to a functional on
\(\mathfrak h^*\) and use finite-dimensional biduality. Evaluation
of the original integer simple-root expansions gives the height
identity. Its sign and nonvanishing follow from the defining
same-sign property of the base. \(\square\)
