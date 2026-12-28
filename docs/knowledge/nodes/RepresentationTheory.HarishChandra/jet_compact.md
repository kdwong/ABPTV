---
id: harish_chandra.jet_compact
title: Compact equivariance of the evaluation coefficients
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_precomposition
- harish_chandra.jet_equivariance
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetCompact
  declarations:
  - Langlands.HarishChandra.Jet.evaluation_equivariant
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact equivariance of the evaluation coefficients

Let $`q:V\to E`$ be nonzero. Suppose $`\alpha`$ is a linear
automorphism of the nilradical and $`k,h`$ act on $`V,E`$ with
$`qk=hq`$ and $`kD_X^j=D^j_{\alpha X}k`$ for $`j=0,1`$.

**Lemma.** For the affine action by precomposition, each
coefficient satisfies $`q_n k=h q_n`$.

**Proof.** The operator $`F(u)=h u k^{-1}`$ fixes $`q`$ and satisfies
$`FS_X=S_{\alpha X}F`$ and $`FT_X=T_{\alpha X}F`$. It preserves the
bilinear form since $`T_X S_Y q=B(Y,X)q`$ and $`q\ne0`$.
Apply naturality of the formal solution to $`F`$. $`\square`$
