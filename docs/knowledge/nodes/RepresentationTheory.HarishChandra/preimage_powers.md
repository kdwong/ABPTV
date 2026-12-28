---
id: harish_chandra.preimage_powers
title: Lifting a generating set of operators through an evaluation quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_power
- harish_chandra.powers_morphism
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PreimagePowers
  declarations:
  - Langlands.HarishChandra.Jacquet.power_image
  - Langlands.HarishChandra.Jacquet.power_preimage
  - Langlands.HarishChandra.Jacquet.power_preimage_succ
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Lifting a generating set of operators through an evaluation quotient

**Lemma.** Let $`q:V\to E`$ be surjective. Let $`N`$ and $`M`$ be
sets of operators on the respective spaces. For every $`X\in N`$
assume that $`qX=0`$ or that $`qX=Yq`$ for some $`Y\in M`$.
Conversely suppose every $`Y\in M`$ admits such a lift. Then for
each $`j\geq0`$,

$$
 q(N^j V)=M^j E,\qquad q^{-1}(M^j E)=\ker q+N^j V.
$$

For a subspace $`B`$ containing $`\ker q`$ and for each $`Y\in M`$,
suppose some lift of $`Y`$ maps $`q^{-1}(M^j E)`$ into $`B`$. Then
$`q^{-1}(M^{j+1}E)\subseteq B`$.

**Proof.** Induct on $`j`$ for the image, using the two conditions
on generators for the two inclusions. Take inverse images for the
second equality. For the last assertion $`qB`$ contains every
$`Y M^j E`$, hence contains $`M^{j+1} E`$. Use $`\ker q\subseteq B`$.
$`\square`$
