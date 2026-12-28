---
id: harish_chandra.finite_central_orbit
title: Central orbits for a possibly disconnected compact group
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.invariant_coefficient
- harish_chandra.flat_denominator
- harish_chandra.finite_open_orbit
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.FiniteCentralOrbit
  declarations:
  - Langlands.HarishChandra.Orbit.finite_orbit_of_differential
  - Langlands.HarishChandra.Osborne.finite_central_orbit
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Central orbits for a possibly disconnected compact group

**Proposition.** In a finite-dimensional rational representation of a complex affine group with finite-dimensional Lie algebra, every vector killed by the differential has a finite orbit. In particular each element of the centre of the Lie algebra of a Harish-Chandra pair has finite orbit under the compact action.

**Proof.** Fix a basis. For each coordinate of the orbit map subtract its value at the identity. Every left-invariant derivation kills the difference, so the difference vanishes on a principal open neighbourhood of the identity. A product of the finitely many defining functions gives a principal open neighbourhood fixing the vector. Apply the finite orbit lemma. For the last assertion use the adjoint representation and the fact that the differential is the bracket with the compact Lie algebra. $`\square`$
