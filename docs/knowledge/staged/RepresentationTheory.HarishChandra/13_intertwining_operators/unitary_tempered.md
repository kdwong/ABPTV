---
id: unitary_shimura.unitary_tempered
title: One ordinary exponent test for a unitary Levi module
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.real_directions_span
- unitary_shimura.hermitian_tempered
- unitary_shimura.opposite_tempered
- unitary_shimura.hermitian_harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.UnitaryTempered
  declarations:
  - Langlands.RealCoveringGroups.HasTemperedExponents.unitary_pair
---

# One ordinary exponent test for a unitary Levi module

**Theorem.** Let $`E`$ be a simple unitarizable Harish-Chandra module for a complexified real Levi algebra and an algebraic compact group. Suppose the real compact action is Zariski dense. Use real split coordinates and a generating set of real root vectors for the chosen minimal nilradical. Assume the opposite system is related to this system by compact conjugation and a change of split coordinates preserving the Levi half sum and the simple Levi roots as a set. If $`E`$ satisfies the ordinary tempered exponent criterion for the first system, then $`E^\vee`$ satisfies it for that system and $`E`$ satisfies it for the opposite system.

**Proof.** The invariant inner product is a nonzero invariant sesquilinear form. The elements $`1\otimes X`$ span the complexification, so the contragredient theorem applies to the indicated real directions. Compact conjugation gives the other assertion by the proposition on opposite systems. $`\square`$
