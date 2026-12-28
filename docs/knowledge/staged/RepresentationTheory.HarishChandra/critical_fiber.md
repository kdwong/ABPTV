---
id: harish_chandra.critical_fiber
title: A critical point on a compact common zero set
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_accretive
- harish_chandra.compact_majorant
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CriticalFiber
  declarations:
  - Langlands.HarishChandra.Jacquet.critical_fiber
---

# A critical point on a compact common zero set

**Lemma.** Let $`L`$ be compact and $`e\in L`$. Let $`p_i:L\to \mathbb R_{\geq0}`$ be continuous, each vanishing at $`e`$, and
let $`F,D:L\to\mathbb R`$ be continuous with $`F(e)=0`$.
Suppose that for each $`x\in L`$ there is a curve through $`x`$ at
time zero along which $`F`$ has derivative $`D(x)`$ and all $`p_i`$
have derivative zero. There is a common zero $`x`$ of the $`p_i`$
with $`F(x)\ge0`$ and $`D(x)=0`$.

**Proof.** Otherwise, at each point of the compact set
$`\lbrace F\ge0,\space D=0\rbrace`$ one has $`F<n p_i`$ for some $`i`$ and positive
integer $`n`$. Finitely many such open sets cover this compact
set. Let $`P`$ be the sum of their $`np_i`$. The maximum of $`F-P`$
on $`L`$ is nonnegative by evaluation at $`e`$. At a maximum the
given curve yields $`D=0`$, and $`F\ge P\ge0`$. The finite cover
gives $`F<P`$, a contradiction. $`\square`$
