---
id: harish_chandra.identity_system
title: The identity system on a single inducing family
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.standard_system
- harish_chandra.simple_parameter
- harish_chandra.regular_specialization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.IdentitySystem
  declarations:
  - Langlands.HarishChandra.identity_system
---

# The identity system on a single inducing family

**Proposition.** Suppose a family of representations with a common admissible rational compact action is irreducible at the specified specialization. Index copies of this family by any set with any chamber labels. For all ordered pairs the identity maps form a simultaneous system of standard operators. Every endomorphism at the specialization is a unique scalar multiple of the identity.

**Proof.** The coefficients of the identity family are constant functions, hence regular everywhere. All the product relations hold identically. Schur's lemma at the given specialization proves the uniqueness assertion. $`\square`$
