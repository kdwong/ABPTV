---
id: unitary_shimura.product_spherical_petite_classification
title: Spherical petite classification for a product
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.product_compact_petite_level
- unitary_shimura.product_cartan_roots
- unitary_shimura.petite_weyl_definition
- unitary_shimura.compact_component_multiplicity
- unitary_shimura.spherical_multiplicity_dual_invariants
- unitary_shimura.tensor_product_irreducibility
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductWeylSign
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductSphericalPetiteClassification
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceProductCartan
  declarations:
  - Langlands.RealCoveringGroups.exists_productCompactLieStructure
  - Langlands.RealCoveringGroups.containsRootPairSign_externalTensor_right_iff
  - Langlands.RealCoveringGroups.isPetiteWeylRepresentation_externalTensor_iff
  - Langlands.RealCoveringGroups.sphericalPetiteClassification_prod
  - Langlands.RealCoveringGroups.sphericalPetiteClassification_reindex_iff
  - Langlands.RealCoveringGroups.exists_sphericalPetiteClassification_prod_of_root_decomposition
verification:
  alignment: pending
---

# Spherical petite classification for a product

**Lemma.** Suppose the simple roots of a based root system are the
disjoint union of the simple roots of two based root systems, with
adjacency preserved within each factor and with no adjacency across
factors. Assume that all three systems have no embedded $`G_2`$.
Suppose that the Weyl group homomorphism to the product sends each
simple reflection to its factor reflection. An external tensor
product of two nonzero Weyl representations, pulled back along this
homomorphism, is petite if and only if both factors are petite.

**Proof.** The two reflections of an adjacent pair act in a single
factor. In that factor the simultaneous negative eigenspace tensored
with the other representation space is the simultaneous negative
eigenspace in the product. To see the equality, expand a vector in
coordinates along a basis of the other representation space. Since
that space is nonzero, the simultaneous negative eigenspace in the
product is zero precisely when the factor eigenspace is zero. The
sign criterion of [[node:unitary_shimura.petite_weyl_definition|Definition 9.1]] gives the assertion. $`\square`$

**Proposition.** Let two compact groups with finite compact Cartan
intersections and prescribed rotation families satisfy the spherical
petite classification. Endow their product with the union of those
families, each included in its factor. Use the product isomorphism
of compact normalizer quotients and suppose the Weyl petiteness
condition is given by the root and reflection correspondence of the
preceding lemma. Then both spherical petite assertions hold for the
product.

**Proof.** A smooth finite-dimensional irreducible complex
representation of the compact product is an external tensor product
of smooth irreducible representations. The compact level bound is
equivalent to the bounds on these factors. Its spherical multiplicity
is the external tensor product of their spherical multiplicities.
For a finite compact Cartan intersection, a nonzero invariant vector
and a nonzero invariant functional imply one another by averaging.
Hence the product is spherical precisely when its two factors are
spherical. If it is petite and spherical, each factor multiplicity
is irreducible and petite by hypothesis. Their external tensor
product is irreducible and, by the Weyl comparison, petite.

Conversely, decompose an irreducible petite representation of the
product Weyl group into its irreducible factors. The Weyl comparison
gives petiteness for each factor. Each factor occurs in a corresponding
spherical petite multiplicity, and the individual irreducibility
assertion implies that it exhausts that multiplicity. The external
tensor product of the two resulting compact representations realizes
the original Weyl representation as its entire spherical
multiplicity. This proves the constituent equality. $`\square`$

**Corollary.** For a product whose roots and coroots decompose
into the two factors, the quotient isomorphism is determined by
the factor Weyl identifications. The prescribed quarter turns in
the factors give the prescribed reflection classes of the product.
Both assertions hold for every simple base.

**Proof.** Use the product of the factor Weyl identifications
and the root-system Weyl comparison on the two blocks. Under the
product normalizer isomorphism each quarter turn has one factor
as given and the other equal to the identity. The union base and
the factor pairing formulas give the hypotheses of the product
classification. Use the independence of the petite condition
from the simple base. $`\square`$

In the corollary, index the combined family by the roots of the
product. This is legitimate because surjective reindexing of a
family tests the same compact tangent vectors. Thus the compact
level bounds, the constituent set, and the two spherical petite
assertions are invariant under this change of indices.

**Lemma.** The literal product of two compact Lie subgroups in
Hausdorff ambient groups has the product Lie structure under its
coordinate isomorphism with the product of the two subtype groups.

**Proof.** The coordinate map from the product of the two subtype
groups to the literal subgroup product is continuous and bijective.
Its domain is compact and its codomain is Hausdorff. Transport the
Lie structure along this homeomorphism. $`\square`$
