---
id: harish_chandra.central_change
title: Independence of the lifted chamber from its grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_positive
- harish_chandra.graded_graph
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralChange
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.IsGradedBy.central_change
---

# Independence of the lifted chamber from its grading

**Lemma.** Suppose $`r:\mathfrak g_1\to\mathfrak g`$ is a split
central projection with Lie section $`j`$, the Levi embeddings are
$`e_1,e`$, and $`re_1=es`$. Let $`b,b'`$ be two elements of the larger
Levi. If the same splitting $`A`$ is graded by both $`sb`$ and
$`sb'`$, then any splitting $`B`$ graded by $`b`$ is graded by $`b'`$.

**Proof.** Taking Levi coordinate zero in the graph of $`A`$ shows
that the positive subspaces for $`e(sb)`$ and $`e(sb')`$ are identical.
Their images under $`j`$ are the positive subspaces for $`e_1b`$
and $`e_1b'`$, respectively. Hence the two graph conditions for
$`B`$ coincide. $`\square`$
