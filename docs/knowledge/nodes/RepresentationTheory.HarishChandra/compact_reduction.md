---
id: harish_chandra.compact_reduction
title: Passage from polynomial sections to constant sections under admissibility
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_sections
- harish_chandra.finite_projection
- harish_chandra.central_translate
- harish_chandra.polynomial_reduction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.CompactReduction
  declarations:
  - Langlands.HarishChandra.regularSections.constant_values
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Passage from polynomial sections to constant sections under admissibility

**Proposition.** Suppose $`V`$ is admissible and rational for a
linearly reductive compact pair. In the notation of
[[node:harish_chandra.regular_sections]] let $`R=\mathcal R_T(F)`$,
with $`g(tx)=Tg(x)`$. If $`\mathcal W(0)=V`$, then $`g`$ sends every
constant section to $`R`$.

**Proof.** Choose a finite sum $`U`$ of full isotypic spaces
containing the vector in question and the central projection onto
$`U`$ given by [[node:harish_chandra.finite_projection]]. Every
$`u\in U`$ is the constant term of some $`x\in\mathcal W`$.
The values of $`x`$ span a finite-dimensional space. By
[[node:harish_chandra.central_translate]] the projection acts on
this space by a finite linear combination of translations. It
therefore takes $`x`$ into $`\mathcal W`$, and the projected section
has constant term $`u`$ and takes values in $`U`$. Apply
[[node:harish_chandra.polynomial_reduction]] on $`U`$. $`\square`$
