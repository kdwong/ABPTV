---
id: harish_chandra.eigenform_head
title: The head detected by an ordinary eigenform
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_eigenforms
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.EigenformHead
  declarations:
  - Langlands.HarishChandra.Jacquet.eigenform_head
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The head detected by an ordinary eigenform

**Lemma.** Let $`V`$ have an ordinary eigenform of exponent $`\chi`$ for a specified grading and nilradical. If no proper submodule has this exponent, then $`V`$ has a greatest proper submodule.

**Proof.** Fix such an eigenform $`f\ne0`$. The common kernel of its translates is stable and is proper because the identity is among the translating operators. Restriction to any proper submodule is an eigenform of the same exponent and hence vanishes. Thus the common kernel contains every proper submodule. $`\square`$
