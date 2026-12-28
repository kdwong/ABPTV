---
id: harish_chandra.section_relations
title: Extension of a first order identity from vectors to polynomial sections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_sections
- harish_chandra.central_translate
- harish_chandra.compact_defect
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SectionRelations
  declarations:
  - Langlands.HarishChandra.regularSections.relation
  - Langlands.HarishChandra.regularSections.compact_differential
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Extension of a first order identity from vectors to polynomial sections

**Lemma.** Suppose $`\Phi`$ is a linear map on vector functions
with $`\Phi(tx)=T\Phi(x)`$ and write $`\phi(v)`$ for its value on the
constant section $`v`$. Let $`R=\mathcal R_T(F)`$. If $`L,B`$ are linear
endomorphisms of $`V`$ and
$`\phi(Lv)+T\phi(Bv)\in TR`$ for all $`v`$, then
$`\Phi(Lx)+T\Phi(Bx)\in TR`$ for every polynomial section $`x`$.
If $`\rho`$ is the compact action of an algebraic pair and
$`x\in\mathcal W`$, then $`\Phi(d\rho(Z)x)\in R`$ for every compact
Lie algebra element $`Z`$.

**Proof.** For a vector monomial the first expression is a power
of $`T`$ applied to the expression for a constant. Use $`T R\subseteq R`$
and linearity. The compact differential commutes with every
compact endomorphism by differentiation. On the finite-dimensional
span of the values of $`x`$ it therefore acts by a linear combination
of translations, by [[node:harish_chandra.central_translate]].
Apply $`\Phi`$ and the definition of $`\mathcal W`$. $`\square`$
