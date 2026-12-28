---
id: harish_chandra.compact_oscillation
title: Control of the oscillation by the compact derivatives
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_directions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDirections
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactDirections.oscillation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Control of the oscillation by the compact derivatives

**Lemma.** Suppose the compact direction condition holds. Given $`U`$ a neighborhood of $`e`$ and $`\delta>0`$, there is a neighborhood $`U'`$ of $`e`$ on which

$$
 |r(f)(e)-r(f)(k)|\le\delta M
$$

simultaneously for all $`M\ge0`$ and all $`f`$ with $`|r(D_j f)|\le M`$ on $`U`$ for every $`j`$.

**Proof.** Along each of the specified paths the derivative is bounded in modulus by $`\sum_j |w_j(t)| M\le\delta M`$. Use the mean value inequality on $`[0,1]`$. $`\square`$
