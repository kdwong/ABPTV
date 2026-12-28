---
id: harish_chandra.joint_actions
title: Joint actions and the comparison of subquotients
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.DistinguishedRestrictionComparison
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.DistinguishedSubquotientOrbit
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointRepresentationClasses
  declarations:
  - Langlands.RealCoveringGroups.HasDistinguishedSubquotientRestrictionComparison
  - Langlands.RealCoveringGroups.JointCompactTypeSubquotientsEquivalent
  - Langlands.RealCoveringGroups.JointRepresentation
  - Langlands.RealCoveringGroups.JointRepresentation.IsIsomorphic
  - Langlands.RealCoveringGroups.JointRepresentation.isomorphismSetoid
  - Langlands.RealCoveringGroups.JointRepresentation.IsomorphismClasses
---

# Joint actions and the comparison of subquotients

A joint representation consists of a group action and a Lie algebra action on the same complex vector space. An isomorphism intertwines both actions. The comparison of distinguished subquotients uses the induced actions on the corresponding quotients.

The following entries give the precise hypotheses and applications.

- [[node:unitary_shimura.distinguished_factor|Uniqueness of the pseudospherical constituent at fixed infinitesimal character]]
- [[node:unitary_shimura.linear_pseudospherical_criteria|Linear compact types and finite-index unitarity criteria]]
- [[node:unitary_shimura.pseudospherical_compact_type_coefficients|Reflection of compact-type coefficients in an affine family]]
