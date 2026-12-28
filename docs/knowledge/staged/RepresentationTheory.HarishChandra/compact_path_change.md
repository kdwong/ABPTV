---
id: harish_chandra.compact_path_change
title: Changing the directions along short compact paths
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_directions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactPathChange
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactDirections.change
---

# Changing the directions along short compact paths

**Proposition.** Let $`(D_j)`$ be a finite family of compact directions
at the identity, in the sense of [[node:harish_chandra.compact_directions|short paths]].
Let $`(E_i)`$ be a finite family of derivations tangent to curves at
each compact point. Suppose that there are constants $`c_{ji}`$ with
$`D_j=\sum_i c_{ji} E_i`$. Then $`(E_i)`$ also satisfies the short path
condition.

**Proof.** Use the original paths and replace the velocity coefficients
$`w_j(t)`$ by $`v_i(t)=\sum_j w_j(t)c_{ji}`$. The chain rule along the
path in these coordinates follows by substitution and interchange
of the finite sums. Put $`B=1+\sum_{j,i}|c_{ji}|`$. Then
$`\sum_i|v_i(t)|\le B\sum_j|w_j(t)|`$. For a prescribed bound $`\delta`$
use the original short paths with bound $`\delta/B`$. $`\square`$
