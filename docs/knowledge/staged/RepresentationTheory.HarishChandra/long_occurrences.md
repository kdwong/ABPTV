---
id: harish_chandra.long_occurrences
title: The two unique occurrences of the image as a subquotient
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.monoform_socle
- harish_chandra.proper_maps
- harish_chandra.simple_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LongOccurrences
  declarations:
  - Langlands.HarishChandra.long_occurrences
---

# The two unique occurrences of the image as a subquotient

**Theorem.** Let $`T:V\to W`$ be a nonzero morphism of representations over a field. Suppose $`W`$ is monoform and $`\mathrm{Hom}(C,W)=0`$ for every proper submodule $`C`$ of $`V`$. Put $`J=\mathrm{im}T`$. Then $`J`$ is simple. For every submodule $`C\subset V`$ and every nonzero morphism $`q:C\to J`$ one has $`C=V`$ and $`\ker q=\ker T`$, viewed in $`V`$. For every submodule $`D\subset W`$ and every nonzero morphism $`q:D\to J`$ one has $`D=J`$ and $`q`$ is injective.

**Proof.** The vanishing criterion gives simplicity and the greatest proper kernel. Composing $`q:C\to J`$ with the inclusion shows $`C=V`$. By simplicity $`q`$ is surjective, so the uniqueness of the maximal submodule identifies its kernel. A nonzero map $`D\to J`$ is injective by monoformness after composition with the inclusion. Since $`D`$ is nonzero it contains $`J`$, the least nonzero submodule of $`W`$. The restriction of $`q`$ to $`J`$ is nonzero by injectivity and hence surjective. Injectivity then implies $`D=J`$. $`\square`$
