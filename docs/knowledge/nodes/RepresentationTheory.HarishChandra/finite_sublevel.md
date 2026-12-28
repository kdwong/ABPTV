---
id: harish_chandra.finite_sublevel
title: Finite compact spectral subspaces for representations separated by evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.integral_directions
- harish_chandra.sublevel_annihilator
- harish_chandra.finite_by_translates
- harish_chandra.finite_map_orbit
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSublevel
  declarations:
  - Langlands.HarishChandra.Casimir.IsCompactForm.finite_sublevel
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite compact spectral subspaces for representations separated by evaluation

**Theorem.** Let $`(\rho,\sigma)`$ be an algebraic $`(\mathfrak g,K)`$-module. Suppose the compact family has integral span and that a linear map to a finite-dimensional space separates vectors by its compact translates. For every real $`b`$, the sum of compact Casimir eigenspaces of real eigenvalues at most $`b`$ is finite-dimensional.

**Proof.** For each integral direction of a spanning family, the polynomial relation on this sum is uniform. Apply the finite-dimensionality theorem on infinitesimal translates of the inclusion. The proposition on finite separating translates proves the assertion. $`\square`$
