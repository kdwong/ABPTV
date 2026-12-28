---
id: unitary_shimura.product_compact_petite_level
title: The compact level on a product
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_type_level
- unitary_shimura.tensor_product_irreducibility
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCompactPetiteLevel
  declarations:
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_externalTensor_iff
verification:
  alignment: pending
---

# The compact level on a product

**Proposition.** Let two nonzero finite-dimensional smooth compact
representations be given, with a family of root curves in each
factor. The external tensor product has level at most $`c`$ for the
combined family if and only if each factor has level at most $`c`$
for its own family.

**Proof.** Along a curve in the first factor, each map
$`vmapsto votimes w`$ intertwines the orbit maps for fixed $`w`$.
Differentiating proves that the imaginary differential acts on the
first factor alone. Interchanging the factors gives the second
formula. Tensoring an endomorphism with the identity on a nonzero
space preserves its eigenvalue set, as follows by taking coordinates
in a basis of that space. Apply these equalities to every curve in
the combined family. $`\square`$
