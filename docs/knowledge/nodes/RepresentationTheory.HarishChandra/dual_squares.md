---
id: harish_chandra.dual_squares
title: The negative sum of squares on the real dual
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.casimir_difference
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DualSquares
  declarations:
  - Langlands.HarishChandra.Casimir.dual_laplacian
  - Langlands.HarishChandra.Casimir.dual_scalar
  - Langlands.HarishChandra.Casimir.eigenvalue_of_dual
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The negative sum of squares on the real dual

**Lemma.** Let $`V`$ be a real vector space, $`Z_i`$ endomorphisms and $`C=-\sum_i Z_i^2`$. The negative sum of squares for the transposes is $`C^t`$. In particular if $`C=cI`$ then the corresponding operator on the dual is scalar with the same value. If $`V`$ is finite dimensional, every eigenvalue of $`C^t`$ is an eigenvalue of $`C`$.

**Proof.** Transposition commutes with squaring. For the last assertion, a nonzero form in the kernel of $`C^t-r`$ annihilates the image of $`C-r`$. Thus $`C-r`$ is not surjective. In finite dimension its kernel is then nonzero. $`\square`$
