---
id: harish_chandra.compact_multiplicities
title: Compact types and normalizer multiplicities
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactComponentMultiplicity
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactMultiplicityWeylAction
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactOccurrenceBijection
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactTypeLevel
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactTypes
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerIsotypicMultiplicity
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerMultiplicityDuality
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerQuotients
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SphericalMultiplicityDualInvariants
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SphericalMultiplicityPullback
  declarations:
  - Langlands.RealCoveringGroups.compactComponentNormalizerQuotientMap
  - Langlands.RealCoveringGroups.compactComponentNormalizerQuotientEquiv
  - Langlands.RealCoveringGroups.sphericalCompactMultiplicityRestriction
  - Langlands.RealCoveringGroups.sphericalCompactMultiplicityRestrictionEquiv
  - Langlands.RealCoveringGroups.CompactMultiplicity
  - Langlands.RealCoveringGroups.compactMultiplicityRepresentation
  - Langlands.RealCoveringGroups.compactMultiplicityRepresentationEquivNormalizer
  - Langlands.RealCoveringGroups.compactMultiplicityRepresentationCongr
  - Langlands.RealCoveringGroups.JointRepresentation.ContainsCompactType
  - Langlands.RealCoveringGroups.HasRepresentationLevelAtMost
  - Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost
  - Langlands.RealCoveringGroups.CompactType
  - Langlands.RealCoveringGroups.compactTypeMk
  - Langlands.RealCoveringGroups.normalizerIsotypicSubrepresentation
  - Langlands.RealCoveringGroups.normalizerIsotypicEvaluationEquiv
  - Langlands.RealCoveringGroups.normalizerMultiplicityDualEquiv
  - Langlands.RealCoveringGroups.normalizerQuotientMap
  - Langlands.RealCoveringGroups.normalizerQuotientComapEquiv
  - Langlands.RealCoveringGroups.normalizerSphericalMultiplicityEquivDualInvariants
  - Langlands.RealCoveringGroups.sphericalCompactMultiplicityEquivDualInvariants
  - Langlands.RealCoveringGroups.representationContragredientEquiv
  - Langlands.RealCoveringGroups.normalizerSphericalMultiplicityEquiv_comp_of_map_eq
  - Langlands.RealCoveringGroups.normalizerSphericalPrecomp
  - Langlands.RealCoveringGroups.normalizerSphericalMultiplicityEquiv_precomp
---

# Compact types and normalizer multiplicities

A compact type is an isomorphism class of smooth irreducible finite-dimensional representations of the compact group. The multiplicity space of a representation in a restriction is the space of intertwining maps. In the normalizer construction the two actions on the source and target induce an action on this space.

The following entries give the precise hypotheses and applications.

- [[node:unitary_shimura.compact_component_multiplicity|Spherical multiplicity and the compact identity component]]
- [[node:unitary_shimura.compact_multiplicity_weyl_action|The Weyl representation on the contravariant multiplicity space]]
- [[node:unitary_shimura.compact_type_level|Spectral level of compact types]]
- [[node:unitary_shimura.distinguished_factor|Uniqueness of the pseudospherical constituent at fixed infinitesimal character]]
- [[node:unitary_shimura.notation|Split real groups, central covers, and Hermitian modules]]
- [[node:unitary_shimura.root_endpoint_and_weyl_comparisons|The prescribed endpoint commutator and generation of Weyl invariance]]
- [[node:unitary_shimura.spherical_multiplicity_dual_invariants|The spherical multiplicity as the dual of the fixed space]]
