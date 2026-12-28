---
id: harish_chandra.cokernel_exponent
title: Elimination of the evaluation term in a quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_tests
- harish_chandra.jacquet_torsion
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CokernelExponent
  declarations:
  - Langlands.HarishChandra.Jacquet.cokernel_exponent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Elimination of the evaluation term in a quotient

**Proposition.** Let $`X\xrightarrow{T}V\xrightarrow{q}Z`$ be linear maps with $`qT=0`$ and $`q`$ onto. Let $`e:V\to E`$ be linear with $`eT`$ onto. Let $`A`$ be an endomorphism of $`V`$ preserving $`\ker e`$, and let $`N`$ be a set of endomorphisms. Suppose the $`N`$-torsion part of $`V^*`$ is contained in the last term of a finite filtration. Suppose its initial term vanishes on $`\ker e`$ and the successive terms are spanned modulo their predecessors by generalized weight vectors of $`-A^*`$ with real parts below $`b\in\mathbb R`$.

If $`0\ne g\in Z^*`$, $`gq`$ is $`N`$-torsion and $`(gq)A=-\eta\thinspace gq`$, then $`\mathrm{Re}\eta<b`$.

**Proof.** Suppose $`\mathrm{Re}\eta\ge b`$. Apply [[node:harish_chandra.jacquet_tests|the filtration estimate]] on $`\ker e`$ at $`-\eta`$. The resulting polynomial $`p`$ satisfies $`p(-\eta)\ne0`$ and $`(gq)p(A)|_{\ker e}=0`$. Hence $`gq`$ annihilates $`\ker e`$. It also annihilates $`T(X)`$. Since $`eT`$ is surjective, $`V=T(X)+\ker e`$. It follows from surjectivity of $`q`$ that $`g=0`$, a contradiction. $`\square`$
