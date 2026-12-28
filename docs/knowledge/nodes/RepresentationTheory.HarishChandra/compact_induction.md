---
id: harish_chandra.compact_induction
title: Algebraic induction from the compact Levi subgroup
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_realization
- harish_chandra.regular_functions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactInduction
  declarations:
  - Langlands.HarishChandra.CompactInduction.translate
  - Langlands.HarishChandra.CompactInduction.ext
  - Langlands.HarishChandra.CompactInduction.separates
  - Langlands.HarishChandra.CompactInduction.lift_unique
  - Langlands.HarishChandra.CompactInduction.space
  - Langlands.HarishChandra.CompactInduction.rational
  - Langlands.HarishChandra.CompactInduction.evaluation
  - Langlands.HarishChandra.CompactInduction.exists_section
  - Langlands.HarishChandra.CompactInduction.lift
  - Langlands.HarishChandra.CompactInduction.evaluation_lift
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic induction from the compact Levi subgroup

**Definition.** For $`i\colon H\to K`$ and an $`H`$-module $`E`$ with action
$`\tau`$, let

$$
 C=\lbrace f\in\mathcal O(K,E): f(i(h)k)=\tau(h)f(k)
      \text{ for every }h\in H,\space k\in K\rbrace.
$$

The action on $`C`$ is right translation, $`(\rho(k)f)(x)=f(xk)`$.
These functions are precisely the
[[node:harish_chandra.compact_realization|compact sections]].
Write $`q(f)=f(1)`$.

**Proposition.** The representation $`C`$ is rational. Evaluation $`q`$ is
$`H`$-equivariant and its compact translates separate $`C`$. For any
rational representation $`U`$ of $`K`$ and any $`H`$-map $`b\colon U\to E`$,
there is a unique $`K`$-map $`\widetilde b\colon U\to C`$ with
$`q\widetilde b=b`$.

**Proof.** Right translation preserves equivariance. The
[[node:harish_chandra.regular_functions|regularity of the translation orbit]]
implies rationality. The equation $`q(\rho(k)f)=f(k)`$ gives both
equivariance on $`H`$ and separation. Define
$`\widetilde b(v)(k)=b(kv)`$. This function satisfies the equivariance
relation. It takes values in the image of the finite-dimensional
compact span of $`v`$, and each coefficient is regular by rationality.
It is a $`K`$-map by the group law. Its value at $`1`$ is $`b(v)`$, and
every $`K`$-map with this property has the displayed formula. $`\square`$
