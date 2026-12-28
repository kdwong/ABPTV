---
id: unitary_shimura.normalized_minimal_trace
title: The convention for the minimal trace in restricted rank zero
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_chamber
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.NormalizedMinimalTrace
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.normalizedTrace
---

# The convention for the minimal trace in restricted rank zero

**Definition.** In positive restricted rank let the minimal half trace be the one specified by the simple walls of the Cartan chamber. For the empty base set the minimal half trace equal to zero. This convention leaves all the other choices fixed. It preserves the conditions on each simple wall, since the existence of a simple wall implies that the base is nonempty.
