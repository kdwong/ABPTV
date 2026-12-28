---
id: harish_chandra.joint_unitarity
title: Unitarizability of joint representations
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.ComplementarySeries
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.ThetaUnitarity
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.UnitarySubquotients
  declarations:
  - Langlands.RealCoveringGroups.complementarySeries
  - Langlands.RealCoveringGroups.distinguishedComplementarySeries
  - Langlands.RealCoveringGroups.JointRepresentation.IsUnitarizable
  - Langlands.RealCoveringGroups.JointRepresentation.IsUnitarizableClass
  - Langlands.RealCoveringGroups.IsUnitarizableJointAction
  - Langlands.RealCoveringGroups.IsUnitarizableDistinguishedConstituent
---

# Unitarizability of joint representations

A joint action is unitarizable if it admits a positive definite Hermitian form invariant under the group action and infinitesimally invariant under the specified real Lie algebra action. The same condition on the induced actions defines unitarizability of a distinguished subquotient.

The complementary series of a family is the set of parameters for which its representations are unitarizable.

The following entries give the precise hypotheses and applications.

- [[node:unitary_shimura.distinguished_constituent_actions|Unitarizability of the Distinguished Subquotient]]
- [[node:unitary_shimura.theta_unitarity_equivalence|Unitarity Equivalence for the Symplectic Shimura Correspondence]]
