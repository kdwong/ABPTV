---
id: unitary_shimura.reductive_compact_normalizer
title: The original compact normalizer and the full reductive Cartan
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_differential_derived_ideal
  - unitary_shimura.compact_normalizer_ambient_cartan
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveCompactNormalizer
  declarations:
    - Langlands.RealCoveringGroups.map_reductive_fundamentalCartan_eq_of_map_fixedPart_eq
    - Langlands.RealCoveringGroups.reductive_ambientCartan_preserved_of_compactCartan_normalizes
verification: {}
---

# The original compact normalizer and the full reductive Cartan

Let \(p:K\to G\) be the original smooth compact homomorphism whose
differential has image the full fixed Lie algebra. Assume the original
reductive algebra, split center and derived Cartan involution. Let
\(\mathfrak b\) be the original fundamental Cartan, characterized by
the self-centralizing fixed part, and put
\(\mathfrak t=(dp)^{-1}(\mathfrak b)\).

**Theorem.** If \(k\in K\) normalizes \(\mathfrak t_{\mathbb C}\)
under the original complexified adjoint action, then \(p(k)\) normalizes
the whole original \(\mathfrak b\).

**Proof.** Normalization of the complexified real subspace implies
normalization of its real part. The full fixed differential range and
adjoint naturality show that \(\operatorname{Ad}(p(k))\) preserves
\(\mathfrak b\cap\mathfrak k\). The original reductive Cartan is the
centralizer of this compact part, including the original central
directions. Consequently the same adjoint action preserves
\(\mathfrak b\). \(\square\)
