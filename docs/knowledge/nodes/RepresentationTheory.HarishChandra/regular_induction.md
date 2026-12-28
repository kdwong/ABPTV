---
id: harish_chandra.regular_induction
title: Regularity of all translates from the affine infinitesimal identities
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_fibre
- harish_chandra.compact_reduction
- harish_chandra.section_levi
- harish_chandra.generic_induction
- harish_chandra.symbol_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.regular_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regularity of all translates from the affine infinitesimal identities

**Theorem.** Fix an affine compact realization of normalized
induction from an irreducible admissible Levi module and the
coordinates $`C_X=R_X-\eta(X)`$ of §10. Assume scalar generation
and quadratic vanishing of the Levi coordinates as in §10.
Let $`g`$ satisfy $`g(tx)=Tg(x)`$ for an injective $`T`$. Write
$`R=\mathcal R_T(F)`$. Suppose that for every regular section
$`x\in\mathcal W`$ and $`X\in\mathfrak g`$, the polynomial section
$`(L_X+tD_X)x`$ has symbol $`C_X`$ relative to $`x`$. Suppose
$`\mathcal W(0)`$ contains a nonzero vector. Then $`g`$ takes
every constant section to $`R`$.

**Proof.** All invariant multipliers preserve $`\mathcal W(0)`$
by scalar generation and the algebra of section symbols.
The first differential identity and quadratic vanishing give
stability of $`q\mathcal W(0)`$ under the infinitesimal Levi action
by [[node:harish_chandra.section_levi]]. The scalar terms from
normalized induction preserve this space automatically. Apply
[[node:harish_chandra.compact_fibre]] and then
[[node:harish_chandra.compact_reduction]]. $`\square`$
