---
id: harish_chandra.ray_head
title: The simple quotient detected by an ordinary lower ray
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.eigenform_head
- harish_chandra.proper_exponents
- harish_chandra.standard_finiteness
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.RayHead
  declarations:
  - Langlands.HarishChandra.Jacquet.ExcludesRay.lower
  - Langlands.HarishChandra.Jacquet.head_of_ordinary
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The simple quotient detected by an ordinary lower ray

**Theorem.** Let $`V`$ be a rational pair module. Let $`q`$ be a separating parabolic evaluation of $`V^\vee`$ into a simple module. Suppose the ordinary exponent bound on $`\ker q`$ at $`\chi`$, and opposite ordinary comparison for all exponents. If the lower ray of $`\chi`$ occurs on the opposite ordinary coinvariants of $`V`$, then $`V`$ has a greatest proper submodule and is finitely generated over the enveloping algebra.

**Proof.** Choose an eigenform at $`\eta`$ on that ray. The lower ray of $`\eta`$ is contained in that of $`\chi`$. Thus the bound on $`\ker q`$ applies at $`\eta`$, and comparison excludes $`\eta`$ on each proper submodule. Apply the eigenform lemma. Any vector outside the greatest proper submodule generates the module as a pair module. Its finite-dimensional compact span therefore generates the module over the enveloping algebra. $`\square`$
