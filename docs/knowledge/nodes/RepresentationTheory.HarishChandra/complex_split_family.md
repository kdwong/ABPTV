---
id: harish_chandra.complex_split_family
title: Complexification of the real split family
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_extension_map
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.ComplexSplitFamily
  declarations:
  - Langlands.HarishChandra.Parabolic.splitExtension_tmul
  - Langlands.HarishChandra.Parabolic.splitExtension_family
  - Langlands.HarishChandra.Parabolic.exists_complex_split_family
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Complexification of the real split family

**Proposition.** Let $`U`$ be a real vector space and
$`a:U\to\mathfrak m`$ a real linear map with central, compact-fixed
values whose images are orthogonal to the compact algebra.
The complex linear extension $`A=a_{\mathbb C}`$ to $`\mathbb C \otimes_{\mathbb R} U`$ has these same properties and
$`A(z\otimes y)=z a(y)`$.

**Proof.** Extend the balanced map $`(z,y)\mapsto z a(y)`$ to the
tensor product. Centrality, fixedness and orthogonality hold on
pure tensors and extend to their sums by linearity. $`\square`$
