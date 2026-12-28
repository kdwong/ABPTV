---
id: unitary_shimura.block_inversions
title: Inversions in a length-additive product of Weyl group elements
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.standard_factorization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.BlockInversions
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.inversion_subadditive
  - Langlands.RealCoveringGroups.StandardIntegral.block_inversions
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Inversions in a length-additive product of Weyl group elements

**Proposition.** Let $`W`$ be a finite Weyl group and let $`\ell(w)=|\mathrm{Inv}(w)|`$ for the positive system under consideration. One has $`\ell(vu)\le\ell(v)+\ell(u)`$. For any $`m\ge0`$, let $`w_0=1`$ and $`w_{j+1}=v_jw_j`$ for $`0\le j<m`$. If $`\ell(w_m)=\sum_{j<m}\ell(v_j)`$, then

$$
 \mathrm{Inv}(w_j)\subseteq\mathrm{Inv}(w_{j+1})
 \qquad(0\le j<m).
$$

**Proof.** Concatenation of reduced expressions proves subadditivity. If any intermediate length were smaller than the corresponding partial sum, repeated subadditivity would give strict inequality at $`m`$. Apply [[node:unitary_shimura.standard_factorization|inclusion of inversions for two length-additive factors]] at each step. $`\square`$
