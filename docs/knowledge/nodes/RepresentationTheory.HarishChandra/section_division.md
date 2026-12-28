---
id: harish_chandra.section_division
title: Division of sections with equal symbols
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.section_symbol
- harish_chandra.vector_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SectionDivision
  declarations:
  - Langlands.HarishChandra.polynomialVectors.cancel
  - Langlands.HarishChandra.HasSectionSymbol.divide
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Division of sections with equal symbols

**Proposition.** Let $`T`$ be injective and $`g(tx)=Tg(x)`$.
Suppose $`q`$ separates compact translates, in the sense that
$`q\rho(k)v=0`$ for every $`k`$ implies $`v=0`$. If $`y,z`$ have the
same symbol relative to $`x`$ as in [[node:harish_chandra.section_symbol]],
then $`y-z=tw`$ for a unique polynomial section $`w`$, and
$`w\in\mathcal W`$.

**Proof.** Equality of compact values gives $`y(0)=z(0)`$.
Subtract the constant term and divide by $`t`$. Such division
is unique since vector polynomials agreeing away from zero
agree everywhere. For every $`k`$, subtraction of the two
symbol identities modulo $`TR`$ gives $`Tg(\rho(k)w)\in TR`$.
Injectivity of $`T`$ implies $`g(\rho(k)w)\in R`$. $`\square`$
