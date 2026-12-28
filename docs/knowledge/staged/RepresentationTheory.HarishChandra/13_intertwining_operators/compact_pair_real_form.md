---
id: unitary_shimura.compact_pair_real_form
title: The compact real form of the algebraic pair
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_lie_paths
- unitary_shimura.compact_conjugate
- unitary_shimura.compact_probability
- harish_chandra.compact_real_form
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactPairRealForm
  declarations:
  - Langlands.RealCoveringGroups.IsCompactRealForm.analyticForm
  - Langlands.RealCoveringGroups.ComplexifiedPair.analyticForm
  - Langlands.RealCoveringGroups.ComplexifiedPair.analyticForm_apply
---

# The compact real form of the algebraic pair

**Proposition.** A smooth compact real form $`r:C\to K`$ with the specified differentials of a finite real spanning family determines the compact group, measure, paths and restrictions required in the proof for standard modules. The resulting inclusion of compact groups is $`r`$. In particular every complexified pair in the sense of the project has this property for any finite real spanning family of the compact Lie algebra.

**Proof.** Restriction is continuous on each regular function and is injective by density. It commutes with complex conjugation in the sense of the preceding lemma on conjugates. Take normalized Haar measure on $`C`$. The short paths are given by the proposition on compact directions. For a complexified pair the differential comparison at the identity is precisely the tangent condition in its definition. $`\square`$
