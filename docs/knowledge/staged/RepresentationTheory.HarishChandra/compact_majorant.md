---
id: harish_chandra.compact_majorant
title: A finite positive sum on a compact set
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactMajorant
  declarations:
  - Langlands.HarishChandra.Jacquet.compact_majorant
---

# A finite positive sum on a compact set

**Lemma.** Let $`T`$ be a compact subset of a space $`U`$ and let
$`F,p_i`$ be continuous real functions on $`U`$. Assume $`p_i\ge0`$
on $`T`$, and at every point of $`T`$ some $`p_i`$ is positive. There
is a finite set $`A`$ of pairs $`(i,n)`$, with $`n`$ a natural number,
such that

$$
 F(x)<\sum_{(i,n)\in A}n p_i(x)\qquad(x\in T).
$$

**Proof.** At each point of $`T`$, a sufficiently large multiple of
a positive member exceeds $`F`$. The open sets on which these
strict inequalities hold cover $`T`$. Choose a finite subcover and
use nonnegativity of all remaining summands. $`\square`$
