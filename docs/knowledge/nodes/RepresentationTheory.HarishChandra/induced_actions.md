---
id: harish_chandra.induced_actions
title: Induced actions and distinguished constituents
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedModule
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedPBW
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComponentPrincipalSeriesRestriction
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInductionStages
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedPrincipalSeries
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.PrincipalSeriesHarishChandra
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.ScalarDistinguishedRestriction
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.ScalarPrincipalSeriesComponents
  declarations:
  - Langlands.RealCoveringGroups.compactLieInductionRelations
  - Langlands.RealCoveringGroups.compactLieInducedModule
  - Langlands.RealCoveringGroups.compactLieInducedGenerator
  - Langlands.RealCoveringGroups.compactLieInducedFiltration
  - Langlands.RealCoveringGroups.compactLieInducedFiltrationPrevious
  - Langlands.RealCoveringGroups.HasNormalizedPrincipalSeriesIdentityComponentRestriction
  - Langlands.RealCoveringGroups.scalarCharacterTwist
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation
  - Langlands.RealCoveringGroups.normalizedPrincipalSeries
  - Langlands.RealCoveringGroups.normalizedPrincipalSeriesLieAction
  - Langlands.RealCoveringGroups.distinguishedJointRepresentation
  - Langlands.RealCoveringGroups.HasSphericalDistinguishedPrincipalSeriesRestriction
  - Langlands.RealCoveringGroups.HasScalarPrincipalSeriesComponentProperties
---

# Induced actions and distinguished constituents

For a Lie algebra inclusion $`\mathfrak k\subseteq\mathfrak g`$ and a $`\mathfrak k`$-module $`E`$, Lie algebra induction gives $`U(\mathfrak g)\otimes_{U(\mathfrak k)}E`$. The filtration comes from the degree filtration on $`U(\mathfrak g)`$. In the principal series the normalization is part of the inducing action. A distinguished quotient carries the actions induced by the compact and Lie algebra actions on the original representation.

The following entries give the precise hypotheses and applications.

- [[node:unitary_shimura.distinguished_factor|Uniqueness of the pseudospherical constituent at fixed infinitesimal character]]
- [[node:unitary_shimura.linear_pseudospherical_criteria|Linear compact types and finite-index unitarity criteria]]
- [[node:unitary_shimura.normalized_induction_stages|The Normalizing Character in Induction in Stages]]
- [[node:unitary_shimura.normalized_principal_series|The Smooth Normalized Principal Series]]
