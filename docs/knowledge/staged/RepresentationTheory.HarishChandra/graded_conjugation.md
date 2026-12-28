---
id: harish_chandra.graded_conjugation
title: Conjugation carries the full graded projection to the new projection
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.conjugate_embeddings
- harish_chandra.graded_graph
- harish_chandra.positive_brackets
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedConjugation
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.IsGradedBy.conjugate
---

# Conjugation carries the full graded projection to the new projection

**Lemma.** Let $`e:(\mathfrak m,C)\to(\mathfrak g,K)`$ be an
embedding of pairs. Let $`A,B`$ be parabolic splittings with
common Levi $`e`$, graded by $`a,b\in\mathfrak m`$, respectively.
Assume $`e(\mathfrak m)`$ is the Lie centralizer both of $`e(a)`$
and of $`e(b)`$. If $`k\in K`$ sends $`e(a)`$ to $`e(b)`$, conjugation
by $`k`$ induces isomorphisms $`\psi`$ of the two parabolics and
$`\phi`$ of their common Levi such that
$`r_B\psi=\phi r_A`$, where $`r_A,r_B`$ are the Levi projections.

**Proof.** The centralizer equalities imply that conjugation
by $`k`$ and $`k^{-1}`$ restricts to the Levi, giving $`\phi`$
and its inverse. The positive eigenspaces for the two
gradings correspond under the same maps. In the graph
description of the first projection, $`X-e(Y)`$ belongs to
the first positive subspace. Hence
$`\mathrm{Ad}(k)X-e(\phi Y)`$ belongs to the second.
Applying this argument also to the inverse shows that
conjugation carries one parabolic isomorphically onto the
other and identifies the two projection graphs. $`\square`$
