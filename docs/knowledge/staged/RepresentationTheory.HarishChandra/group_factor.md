---
id: harish_chandra.group_factor
title: Factorization of closed embeddings of compact groups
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
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupFactor
  declarations:
  - Langlands.HarishChandra.GroupEmbedding.factor
---

# Factorization of closed embeddings of compact groups

**Proposition.** Let $`j:H\hookrightarrow K`$ and $`e:C\hookrightarrow K`$
be closed embeddings. If $`\ker j^*\subset\ker e^*`$, then there
exists a closed embedding $`n:C\hookrightarrow H`$ such that $`jn=e`$,
$`n^*j^*=e^*`$ and $`dj\circ dn=de`$.

**Proof.** Surjectivity of $`j^*`$ gives a unique factorization
of $`e^*`$ through $`j^*`$. Its second factor is surjective because
$`e^*`$ is. On points the resulting map $`n`$ satisfies $`jn=e`$,
so it is multiplicative by injectivity of $`j`$. Differentiate the
pullback identity at the identity element. $`\square`$
