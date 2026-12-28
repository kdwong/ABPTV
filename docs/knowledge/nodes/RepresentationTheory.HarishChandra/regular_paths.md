---
id: harish_chandra.regular_paths
title: Composition along oriented strings of regular specializations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_specialization
- harish_chandra.jacquet_pullback
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularPaths
  declarations:
  - Langlands.HarishChandra.Jacquet.eigenforms_of_injection
  - Langlands.HarishChandra.IsRegularSpecialization.path
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Composition along oriented strings of regular specializations

**Lemma.** If the space of ordinary eigenforms on $`W`$ is nonzero and $`T:V\to W`$ induces an injection by pullback, the corresponding space on $`V`$ is nonzero.

**Proof.** Pull back a nonzero form. Injectivity and preservation of zero prove the assertion. $`\square`$

**Proposition.** Let $`r`$ be an oriented adjacency relation on a set $`I`$. For each $`i\in I`$ fix a family $`V_{i,z}`$ with rational admissible compact action, independent of $`z`$, for the same reductive compact algebraic group. Fix nilradical operators, a grading and an ordinary weight at $`x`$. Suppose that whenever $`i\thinspace r\thinspace j`$, there exists a [[node:harish_chandra.regular_specialization|regular specialization]] $`V_{i,x}\to V_{j,x}`$ whose pullback is injective on the ordinary eigenforms. The same existence holds whenever $`j`$ is reachable from $`i`$ by a finite string of such steps.

**Proof.** Use the identity for the empty string. Append the final factor, applying stability of regular specializations under composition and [[node:harish_chandra.jacquet_pullback|composition of pullbacks]]. $`\square`$
