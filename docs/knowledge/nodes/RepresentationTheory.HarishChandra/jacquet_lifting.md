---
id: harish_chandra.jacquet_lifting
title: Polynomial projection in the nilradical completion
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_completion
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetLifting
  declarations:
  - Langlands.HarishChandra.Jacquet.weightSpace
  - Langlands.HarishChandra.Jacquet.mem_weightSpace
  - Langlands.HarishChandra.Jacquet.project
  - Langlands.HarishChandra.Jacquet.project_component
  - Langlands.HarishChandra.Jacquet.project_kernel
  - Langlands.HarishChandra.Jacquet.project_weight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Polynomial projection in the nilradical completion

**Definition.** Suppose that $`A`$ preserves all subspaces $`\mathcal N^k V`$. The weight space $`\widehat V_\chi`$ is the common kernel of the maps $`\widehat V\to V/\mathcal N^k V`$ obtained by applying $`A-\chi`$ to the $`k`$-th component.

**Theorem.** Let $`q:V\to W`$ be linear, $`qA=\chi q`$. Suppose $`p_n(\chi)=1`$ and $`p_n(A)\ker q\subset\mathcal N^n V`$ for each $`n\ge0`$. Then

$$
v\longmapsto \big(p_n(A)v\bmod\mathcal N^n V\big)_{n\ge0}
$$

defines a linear map $`P:V\to\widehat V`$ with image in $`\widehat V_\chi`$ and kernel containing $`\ker q`$.

**Proof.** Write $`P_i=p_i(A)`$. The difference $`v-P_i v`$ belongs to $`\ker q`$. For $`i\le j`$, commutativity of polynomials in $`A`$ gives

$$
P_j v-P_i v=P_j(v-P_i v)-P_i(v-P_j v)\in\mathcal N^i V.
$$

This proves compatibility, and the kernel assertion follows from the hypothesis. Finally $`(A-\chi)P_i v=P_i(A-\chi)v\in\mathcal N^i V`$. $`\square`$
