---
id: harish_chandra.section_algebra
title: Polynomial multiplication and the first coefficient at the identity
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.section_symbol
- harish_chandra.symbol_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SectionAlgebra
  declarations:
  - Langlands.HarishChandra.HasSectionSymbol.adjoin
  - Langlands.HarishChandra.HasSectionSymbol.at_one
  - Langlands.HarishChandra.HasSectionSymbol.second_order
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Polynomial multiplication and the first coefficient at the identity

**Proposition.** Suppose $`A_i(t)=L_i+tD_i`$ has symbol $`F_i`$ relative
to every $`x\in\mathcal W`$ and $`F_i(1)=0`$. Suppose for all $`i,j`$
there is a scalar $`c_{ij}`$ with $`qD_iL_j=c_{ij}q`$. Put
$`\mathcal A=\mathbb C[F_i]`$. Every $`a\in\mathcal A`$ occurs as
a symbol relative to every such $`x`$. If $`a`$ is a sum of
$`F_i F_j b`$, $`b\in\mathcal A`$, one can choose the resulting
section $`y`$ so that $`qy(t)=t u(t)`$ for a polynomial $`u`$ satisfying
$`u(0)=c qx(0)`$ for some scalar $`c`$.

**Proof.** The algebra assertion follows by addition and composition
using [[node:harish_chandra.section_symbol]]. For a summand choose
a section $`z`$ with symbol $`b`$ relative to $`x`$ and put
$`y=A_i(t)A_j(t)z`$. Then $`qL_i=0`$ on values of these sections,
and $`u(t)=qD_i A_j(t)z(t)`$ works. Its constant term equals
$`c_{ij}qz(0)=c_{ij}b(1)qx(0)`$. Add the resulting expressions.
$`\square`$
