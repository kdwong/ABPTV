---
id: harish_chandra.central_anti
title: The abelianization from the negative part of the centre
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.restrict_cartan
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralAnti
  declarations:
  - Langlands.HarishChandra.Parabolic.central_anti_decomposition
---

# The abelianization from the negative part of the centre

**Lemma.** Let $`(\mathfrak m,C)`$ be a pair with reductive Lie
algebra. Suppose $`\phi`$ is a complex Lie involution with fixed
algebra $`\mathrm{Lie}C`$. Let $`F:W\to\mathfrak m`$ be a
complex linear map whose range contains the negative eigenspace
of $`\phi`$ on the centre. Then

$$
\mathfrak m=[\mathfrak m,\mathfrak m]+\mathrm{Lie}C+F(W).
$$

**Proof.** Write an arbitrary element as a sum of a derived
element and a central element $`Z`$. Automorphisms preserve the
centre. The two projections of $`Z`$ under $`(1\pm\phi)/2`$ belong
to the compact algebra and $`F(W)`$ respectively. $`\square`$
