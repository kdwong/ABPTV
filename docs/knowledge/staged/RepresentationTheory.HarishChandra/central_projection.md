---
id: harish_chandra.central_projection
title: Projection between two graded parabolics
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_positive
- harish_chandra.parabolic_projection
- harish_chandra.opposite_graph
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralProjection
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.IsGradedBy.central_projection
---

# Projection between two graded parabolics

**Proposition.** Let $`r:\mathfrak g_1\to\mathfrak g`$ be a
split central projection with Lie section $`j`$. Let $`e_1,e`$
be Levi embeddings and $`s:\mathfrak m_1\to\mathfrak m`$ a Lie
map satisfying $`re_1=es`$. Suppose parabolic splittings
$`B,A`$ are graded by $`b,sb`$, respectively. Then $`r`$ induces a
parabolic projection from $`B`$ to $`A`$, with restriction to the
nilradicals a linear isomorphism.

**Proof.** Apply $`r`$ to the graph condition
$`X-e_1Y\in\mathfrak n(e_1 b)`$. It follows that
$`rX-e(sY)\in\mathfrak n(e(sb))`$, so that $`rX`$ has Levi
component $`sY`$. This defines the required Lie map by injectivity
of the inclusion of $`A`$. The previous proposition identifies
the two positive subspaces by $`r`$ and $`j`$. By the graph
description these are the images of the respective nilradicals.
$`\square`$
