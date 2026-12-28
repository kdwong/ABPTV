---
id: harish_chandra.compact_conjugate_differential
title: Differentiation of a conjugate-linear compact intertwiner
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_real_form
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactConjugateDifferential
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.conjugate_differential
---

# Differentiation of a conjugate-linear compact intertwiner

**Lemma.** Let $`S:V\to W`$ be conjugate linear between two algebraic pair modules, intertwining their restrictions to the compact real form. If $`Z`$ is one of the prescribed compact infinitesimal directions, then

$$
 S\thinspace d_V(Z)=d_W(Z)S.
$$

**Proof.** Fix a linear form $`\ell`$ on $`W`$. The functional $`v\mapsto\overline{\ell(Sv)}`$ is complex linear, so it gives a regular coefficient of the compact action on $`V`$. Along the real tangent curve this coefficient is the conjugate of the coefficient obtained from $`\ell`$ and $`Sv`$. Differentiate at zero and use the differential compatibility of the two pair modules. Since conjugation is a continuous real-linear map, it commutes with real differentiation. The linear dual of $`W`$ separates points. $`\square`$
