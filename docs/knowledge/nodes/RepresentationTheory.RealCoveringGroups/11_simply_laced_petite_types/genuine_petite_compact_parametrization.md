---
id: unitary_shimura.genuine_petite_compact_parametrization
title: Parametrization of genuine petite compact types
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.petite_integrated_rotations
- unitary_shimura.petite_rank_two_relations
- unitary_shimura.pseudospherical_cartan_compact_extension
- unitary_shimura.normalizer_type_correspondence
- unitary_shimura.compact_multiplicity_weyl_action
- unitary_shimura.root_endpoint_and_weyl_comparisons
- unitary_shimura.original_split_cartan_type
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteParametrization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassStatement
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteAlgebraicSplitCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteAlgebraicSplitCartanParametrization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPetiteParametrization
  declarations:
  - Langlands.RealCoveringGroups.exists_genuine_petite_compact_type_equiv
  - Langlands.RealCoveringGroups.genuinePetiteCompactParametrization_of_normalizedRootFamily
  - Langlands.RealCoveringGroups.exists_petite_parametrization_on_splitCartan
  - Langlands.RealCoveringGroups.exists_petite_parametrization_on_splitCartan_with_cartan_data
  - Langlands.RealCoveringGroups.exists_original_petite_compact_type_bijection
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 11.1, pp. 729–730
verification:
  alignment: aligned
---

# Parametrization of genuine petite compact types

The statement and proof of the correspondence are given in [[result:11.1]].
The class map is characterized by a relation on representatives. Let
$\widetilde\delta$ be a genuine pseudospherical $\widetilde M$-type,
let $\mu_0$ be its extension of level at most $1/2$ from [[result:5.2]],
and let $\sigma$ be an irreducible petite representation of $W$. A genuine
irreducible petite $\widetilde K$-type $\mu$ corresponds to
$(\widetilde\delta,\sigma)$ if its restriction to $\widetilde M'$ is
equivalent to the tensor product of $\mu_0|_{\widetilde M'}$ with the
pullback of $\sigma^*$ from $W$. The contravariant multiplicity space of
[[result:10.5]] then has Weyl action isomorphic to $\sigma$.

The relation has a representative over every compact type and every pair.
An isomorphism between two related compact types identifies their
Cartan classes by restriction. The uniqueness of the pseudospherical
compact extension and the tensor comparison of [[result:10.2]] then
identify their Weyl classes. Conversely, isomorphisms of both factors
give an intertwiner of the normalizer restrictions. The quarter-rotation
differential identity extends this intertwiner to the compact group.
This gives the asserted bijection on isomorphism classes.

For the original split Cartan, the normalized algebraic root
homomorphisms identify the projected quarter rotations with the
corresponding root reflections. Their lifts generate the covering
normalizer because their squares generate the covered Cartan
intersection. The endpoint criterion makes every rotation at
$2\pi$ equal to the covering involution in simply laced type.
