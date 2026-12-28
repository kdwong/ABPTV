---
id: harish_chandra.radical_action
title: The affine nilradical equations of parabolic induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.radical_multipliers
- harish_chandra.jet_precomposition
- harish_chandra.radical_pairing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.RadicalAction
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.jet_space
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.radical_action
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The affine nilradical equations of parabolic induction

**Proposition.** In the common compact realization at a regular
direction restrict the actions at zero and one to the opposite
nilradical. Precomposition by the former and by their difference
satisfies the affine action conditions with initial value
evaluation and the first derivative form of the direction.

**Proof.** The space of scalar multipliers at evaluation is stable
under commutation with $`\sigma_0(X)`$ for all $`X`$ by the infinitesimal
Iwasawa sum. It contains every linear coefficient of the family.
These commute and have zero evaluation in radical directions.
The first derivative formula supplies the bilinear form. Thus the
precomposition lemma applies. $`\square`$
