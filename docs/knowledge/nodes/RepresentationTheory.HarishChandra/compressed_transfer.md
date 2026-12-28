---
id: harish_chandra.compressed_transfer
title: Specialization on a finite-dimensional direct summand
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.determinant_coefficients
- harish_chandra.polynomial_sections
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.CompressedTransfer
  declarations:
  - Langlands.HarishChandra.compressed_transfer
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Specialization on a finite-dimensional direct summand

**Lemma.** Let $`U`$ be finite dimensional, $`j:U\to V`$ and $`p:V\to U`$ linear with $`pj=1`$. Let $`R`$ be a complex function algebra and $`S`$ determine evaluation at $`x`$. Suppose $`A,B`$ are operator families preserving sections with coefficients in $`R`$, and $`T_z`$ are linear equivalences with $`T_z A(z)=B(z)T_z`$ and $`T_zjp=jpT_z`$ for $`z\in S`$. If $`A(x)`$ acts identically on $`jU`$, then $`pB(x)j`$ is onto.

**Proof.** The endomorphism $`pT_zj`$ is injective by the commutation relation, hence invertible on $`U`$. It conjugates $`pA(z)j`$ to $`pB(z)j`$. Both compressed families have coefficients in $`R`$. The determinant comparison gives the assertion. $`\square`$
