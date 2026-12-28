---
id: harish_chandra.separating_translate
title: Separation on a compact set by a single regular function
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.closed_point
- harish_chandra.compact_real_form
- harish_chandra.compact_majorant
- harish_chandra.invariant_coefficient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SeparatingTranslate
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.translated_square
  - Langlands.HarishChandra.Jacquet.CompactRealForm.separating_translate
---

# Separation on a compact set by a single regular function

**Lemma.** Let $`U`$ be a compact real form of a complex affine
group $`K`$, let $`j:H\hookrightarrow K`$ be a closed embedding,
and let $`T\subseteq U\cap j(H)`$ be compact. Let $`z\in K`$.
For every regular function $`f`$ there is a regular function
$`g`$ with $`g(zu)=\overline{f(zu)}`$ for all $`u\in U`$.
If $`z\notin j(H)`$ there is a regular function $`a`$ with

$$
\mathrm{Re}(a(zu)-a(u))>0\qquad (u\in T).
$$

**Proof.** Translate $`f`$ on the left by $`z`$, take its conjugate
on $`U`$ and translate the resulting regular function back.
If $`z\notin j(H)`$, then $`zu\notin j(H)`$ for each $`u\in T`$.
By the preceding lemma some $`f\in\ker j^*`$ does not vanish at
$`zu`$. Thus the functions $`|f(zu)|^2`$ are nonnegative, with
at least one positive at each point of $`T`$. The compact
majorant lemma with lower bound zero gives a finite sum of
natural multiples which is strictly positive on $`T`$.
Take the corresponding sum of $`fg`$ with $`g`$ chosen as above.
It vanishes on $`T`$ and has precisely those positive values on
$`zT`$. $`\square`$
