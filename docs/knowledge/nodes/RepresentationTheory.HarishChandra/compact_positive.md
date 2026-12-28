---
id: harish_chandra.compact_positive
title: The compact positivity condition from a real form
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.transpose_skew
- harish_chandra.compact_form
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CompactPositive
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.skew_transposes
  - Langlands.HarishChandra.Jacquet.CompactRealForm.compact_form
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The compact positivity condition from a real form

**Theorem.** Suppose $`K_0`$ is a compact real form of $`K`$ with compact directions $`z_i`$. On the real dual of every finite-dimensional rational representation of $`K`$ there is a positive definite real inner product invariant under the compact real group for which all $`d\rho(z_i)^*`$ are skew symmetric. If the compact directions transform orthogonally under $`K`$, they satisfy the compact form conditions.

**Proof.** Take the invariant inner product of the preceding averaging lemma. For each direction apply the transpose differentiation lemma to the common tangent curve for the real coefficients. The same inner product works for every direction. This is the required positivity condition. $`\square`$
