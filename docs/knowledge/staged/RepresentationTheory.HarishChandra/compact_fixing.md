---
id: harish_chandra.compact_fixing
title: The real points fixing a family of vectors
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_zero_derivative
- harish_chandra.invariant_coefficient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactFixing
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.compact_fixing
  - Langlands.HarishChandra.Jacquet.CompactRealForm.fixing_tangent
---

# The real points fixing a family of vectors

**Proposition.** Let $`U`$ be the compact form of an affine group
$`K`$, let $`\rho`$ be a rational representation and let $`S`$ be
any set of vectors. The pointwise stabilizer $`C`$ of $`S`$ in $`U`$
is a compact subgroup. Suppose $`X`$ is in the real span of the
chosen compact directions and $`d\rho(X)v=0`$ for all $`v\in S`$.
Then $`(Xf)(1)=0`$ for every regular function vanishing on $`C`$.

**Proof.** The equations of the stabilizer in $`U`$ are
$`\ell(\rho(k)v)-\ell(v)=0`$ for $`v\in S`$ and all linear
functionals $`\ell`$. Their continuity gives compactness. The left
invariant derivative of each defining function is
$`\ell(\rho(k)d\rho(X)v)=0`$. Apply the theorem on differentiation
at a common zero. $`\square`$
