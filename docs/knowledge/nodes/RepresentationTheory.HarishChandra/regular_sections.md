---
id: harish_chandra.regular_sections
title: Polynomial sections with regular compact translates
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_span
- harish_chandra.polynomial_vectors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularSections
  declarations:
  - Langlands.HarishChandra.regularSections
  - Langlands.HarishChandra.regularSections.mem
  - Langlands.HarishChandra.regularSections.translate
  - Langlands.HarishChandra.regularSections.parameter
  - Langlands.HarishChandra.regularSections.values
  - Langlands.HarishChandra.regularSections.mem_values
  - Langlands.HarishChandra.regularSections.lifted
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Polynomial sections with regular compact translates

**Definition.** Let $`V`$ be a complex representation of $`K`$,
$`g:(\mathbb C\to V)\to M`$ a linear map, and $`R\subseteq M`$
a subspace. Write $`\mathcal W`$ for the space of polynomial sections
$`x`$ such that $`g(\rho(k)x)\in R`$ for every $`k`$. Its space of
constant terms is $`\mathcal W(0)=\lbrace x(0):x\in\mathcal W\rbrace`$.

**Lemma.** Both spaces are $`K`$-stable. If $`g(tx)=Tg(x)`$ for an
endomorphism preserving $`R`$, the former is closed under multiplication
by $`t`$.

**Proof.** A translate of a translate is a translate. The parameter
commutes with translation, and evaluation at zero is equivariant.
$`\square`$
