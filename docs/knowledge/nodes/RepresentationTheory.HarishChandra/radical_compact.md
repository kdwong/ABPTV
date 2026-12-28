---
id: harish_chandra.radical_compact
title: Equivariance of the jets for the compact Levi subgroup
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.radical_action
- harish_chandra.radical_adjoint
- harish_chandra.jet_compact
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.RadicalCompact
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.radical_compact
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Equivariance of the jets for the compact Levi subgroup

**Lemma.** If evaluation is nonzero then for each $`n`$ the
formal evaluation $`Q_n`$ intertwines the compact Levi action.

**Proof.** For each $`h`$ the adjoint action restricts to an
automorphism of the opposite radical. The two infinitesimal
actions transform by that automorphism because they are compatible
with the compact action. The initial evaluation is equivariant,
so the compact equivariance lemma for formal coefficients applies.
$`\square`$
