---
id: harish_chandra.iwasawa_symbol
title: First order scalar identities in Iwasawa directions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.section_relations
- harish_chandra.regular_induction
- harish_chandra.compact_symbols
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IwasawaSymbol
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.translated_section
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.iwasawa_symbol
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# First order scalar identities in Iwasawa directions

**Proposition.** Retain the notation of [[node:harish_chandra.regular_induction]]
and write $`\phi`$ for the restriction of $`\Phi`$ to the constant
sections. Suppose each $`X\in\mathfrak g`$ is a sum $`Y+Z`$ with
$`Z\in\mathfrak k`$ and there is $`c\in\mathbb C`$ such that

$$
 \phi(L_Y v)+T\phi((D_Y-c)v)\in TR
 \quad(v\in V).
$$

Then $`(L_X+tD_X)x`$ has symbol $`C_X`$ relative to each $`x\in\mathcal W`$.

**Proof.** For $`k\in K`$ decompose $`\mathrm{Ad}(k)X=Y+Z`$
and put $`w=\rho(k)x`$. Since $`\eta`$ and the slope vanish on
$`\mathfrak k`$, the translate of the indicated section equals

$$
 C_X(k)w+L_Y w+t(D_Y-c)w+t(cw+D_Zw).
$$

The last three terms have sum in $`\Phi^{-1}(TR)`$ by
[[node:harish_chandra.section_relations]] and regularity of $`w`$.
The equation on the values at zero follows from
[[node:harish_chandra.compact_symbols]]. $`\square`$
