---
id: harish_chandra.casimir_moments
title: Control of the second moment of the compact Casimir difference
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.casimir_difference
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CasimirMoments
  declarations:
  - Langlands.HarishChandra.Casimir.second_moment
  - Langlands.HarishChandra.Casimir.scale_lower_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Control of the second moment of the compact Casimir difference

**Lemma.** Let $`a,e,b\in\mathbb R`$ and suppose $`0\le a x^2+2exy+b y^2`$ for all real $`x,y`$. If $`0\le c`$ and $`b\le c`$, then $`e^2\le a(c+1)`$.

**Proof.** Increase $`b`$ to $`c+1`$, set $`(x,y)=(c+1,-e)`$, and divide by $`c+1>0`$. $`\square`$

**Corollary.** Assume in addition that $`0\le t\le1`$, $`0\le u`$, $`1\le Lt+u`$, $`u^2\le e`$ and $`a\le Mt`$. Then

$$
 1\le 8(L^4+M(c+1))t.
$$

**Proof.** Squaring the first inequality and using $`(r+s)^2\le2r^2+2s^2`$ gives $`1\le2L^2t^2+2e`$. Square again and use the lemma and $`t^4\le t`$. $`\square`$
