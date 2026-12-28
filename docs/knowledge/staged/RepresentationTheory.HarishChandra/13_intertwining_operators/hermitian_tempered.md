---
id: unitary_shimura.hermitian_tempered
title: Temperedness of the admissible contragredient in real directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_transport
- harish_chandra.hermitian_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.HermitianTempered
  declarations:
  - Langlands.RealCoveringGroups.HasTemperedExponents.contragredient
---

# Temperedness of the admissible contragredient in real directions

**Theorem.** Let $`E`$ be a simple admissible module with a nonzero sesquilinear form invariant under a Zariski dense subgroup of the compact algebraic group. Assume the action is skew adjoint for every element of a complex spanning set containing all real split directions used in the test and the chosen nilradical generators. The ordinary tempered exponent condition for $`E`$ implies the same condition for $`E^\vee`$.

**Proof.** Use the surjective conjugate-linear map $`E\to E^\vee`$ defined by the form. This map intertwines all the operators in the test. Apply the transport proposition with complex conjugation and identity changes of the coordinates. $`\square`$
