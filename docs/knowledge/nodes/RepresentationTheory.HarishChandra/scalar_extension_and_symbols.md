---
id: harish_chandra.scalar_extension_and_symbols
title: Complexification, adjoint actions and tensor contractions
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexifiedComplement
  - LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.ScalarTensorSymbols
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexifiedGroupAdjoint
  declarations:
  - Langlands.RealCoveringGroups.submoduleBaseChangeEquiv
  - Langlands.RealCoveringGroups.tensorContractLeft
  - Langlands.RealCoveringGroups.complexifiedGroupAdjoint
  - Langlands.RealCoveringGroups.complexifiedGroupAdjointLieEquiv
---

# Complexification, adjoint actions and tensor contractions

Extension of scalars carries a real subspace to a complex subspace of the complexified ambient space. The complexified adjoint action is obtained by extending the adjoint operators by complex linearity. A contraction in one tensor factor applies a linear functional in that factor.

The following entries give the precise hypotheses and applications.

- [[node:unitary_shimura.distinguished_factor|Uniqueness of the pseudospherical constituent at fixed infinitesimal character]]
- [[node:unitary_shimura.parabolic_compact_differential|Tensor Products, the Adjoint Action and Parabolic Intersections]]
