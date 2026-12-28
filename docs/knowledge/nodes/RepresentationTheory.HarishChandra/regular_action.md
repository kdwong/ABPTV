---
id: harish_chandra.regular_action
title: Right translation of regular vector-valued functions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_functions
- harish_chandra.compact_compatibility
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularAction
  declarations:
  - Langlands.HarishChandra.regularFunctions.rightAction
  - Langlands.HarishChandra.regularFunctions.rational_rightAction
  - Langlands.HarishChandra.regularFunctions.rational_restriction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Right translation of regular vector-valued functions

**Definition.** For an affine algebraic group $`K`$ and a complex vector
space $`E`$ the right translation action of $`K`$ on
[[node:harish_chandra.regular_functions|regular $`E`$-valued functions]]
is $`(R(x)f)(k)=f(kx)`$.

**Lemma.** This action is rational. Moreover restriction of any rational
representation along a group homomorphism $`H\to K`$ which preserves
regularity of scalar functions is rational.

**Proof.** Regularity of the map of all right translates follows from
the coproduct. For the second statement a finite invariant subspace for
$`K`$ is invariant under $`H`$, and the coefficients of the restriction
are pullbacks of the given coefficients. $`\square`$
