---
id: harish_chandra.group_fixed_tangent
title: Differentiation of pointwise fixation
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.group_embedding_properties
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupFixedTangent
  declarations:
  - Langlands.HarishChandra.GroupEmbedding.fixed_tangent
---

# Differentiation of pointwise fixation

**Lemma.** If a vector $`v`$ is fixed by a closed subgroup $`j(H)`$
and the ambient action has differential $`T`$ at $`dj(X)`$, then
$`Tv=0`$.

**Proof.** For every linear form $`\ell`$ the pullback of the
matrix coefficient of $`v`$ and $`\ell`$ is constant. Differentiate
at $`X`$ to obtain $`\ell(Tv)=0`$. Linear forms separate vectors.
$`\square`$
