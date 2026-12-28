---
id: harish_chandra.section_symbol
title: Multiplication on the constant term of a regular section
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_sections
- harish_chandra.regular_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SectionSymbol
  declarations:
  - Langlands.HarishChandra.sectionTranslate
  - Langlands.HarishChandra.HasSectionSymbol
  - Langlands.HarishChandra.HasSectionSymbol.regular
  - Langlands.HarishChandra.HasSectionSymbol.add
  - Langlands.HarishChandra.HasSectionSymbol.smul
  - Langlands.HarishChandra.HasSectionSymbol.constant
  - Langlands.HarishChandra.HasSectionSymbol.mul
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Multiplication on the constant term of a regular section

**Definition.** Let $`\mathcal W`$ be the space of
[[node:harish_chandra.regular_sections]] with $`R=\mathcal R_T(F)`$,
and let $`q:V\to E`$ be a linear map. For $`x\in\mathcal W`$ and a
function $`a:K\to\mathbb C`$, a polynomial section $`y`$ has symbol
$`a`$ relative to $`x`$ if for each $`k\in K`$,

$$
 q\rho(k)y(0)=a(k)q\rho(k)x(0),\qquad
 g(\rho(k)y)-a(k)g(\rho(k)x)\in TR .
$$

**Lemma.** The section $`y`$ belongs to $`\mathcal W`$. Sums and
scalar multiples of such sections give the corresponding sums and
scalar multiples of symbols. A constant scalar acts by the same
scalar on $`x`$. If $`z`$ has symbol $`b`$ relative to $`y`$, then $`z`$
has symbol $`ba`$ relative to $`x`$.

**Proof.** Use $`TR\subseteq R`$ for regularity. The first equation
is linear in the section and its symbol. The second is the same
linear identity after passage to $`M/TR`$. Composition gives the
product in both equations. $`\square`$
