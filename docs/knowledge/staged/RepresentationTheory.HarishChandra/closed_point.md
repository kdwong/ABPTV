---
id: harish_chandra.closed_point
title: Membership in the image of a closed embedding
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.group_embedding
- harish_chandra.group_factor
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.ClosedPoint
  declarations:
  - Langlands.HarishChandra.GroupEmbedding.mem_range
---

# Membership in the image of a closed embedding

**Lemma.** For a closed embedding $`j:H\hookrightarrow K`$ of
complex affine groups and $`x\in K`$, one has $`x\in j(H)`$ if and
only if $`f(x)=0`$ for every $`f\in\ker j^*`$.

**Proof.** Necessity is the defining equality for pullback.
Conversely evaluation at $`x`$ factors through $`j^*`$ by
surjectivity and the kernel inclusion. The resulting complex
point of $`H`$ maps to $`x`$, since regular functions separate points.
$`\square`$
