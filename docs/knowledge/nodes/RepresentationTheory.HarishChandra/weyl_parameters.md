---
id: harish_chandra.weyl_parameters
title: Weyl actions on parameters and reduced expressions
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InducingParameterAction
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ReducedFactors
  declarations:
  - Langlands.RealCoveringGroups.originalComplexInducingParameterAction
  - Langlands.RealCoveringGroups.reducedWeylFactors
---

# Weyl actions on parameters and reduced expressions

Transport a complex-valued real linear form to the Cartan subalgebra using the specified coordinates. The Weyl group acts on these forms by the dual action. The factors associated with a reduced expression record the corresponding successive roots.

The following entries give the precise hypotheses and applications.

- [[node:unitary_shimura.pseudospherical_compact_type_coefficients|Reflection of compact-type coefficients in an affine family]]
- [[node:unitary_shimura.spherical_fpp|The Fundamental Parallelepiped Bound for Spherical Unitarity]]
