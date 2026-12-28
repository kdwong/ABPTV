---
id: harish_chandra.dualizing_image
title: The long map supplied by duality on simple modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.hom_contragredient
- harish_chandra.monoform_head
- harish_chandra.monoform_socle
- harish_chandra.long_comparison
- harish_chandra.standard_finiteness
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.DualizingImage
  declarations:
  - Langlands.HarishChandra.twisted_projection
  - Langlands.HarishChandra.dualizing_image
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The long map supplied by duality on simple modules

Let $`X`$ be a Harish-Chandra module with monoform finite dual $`D`$.
For a surjective endomorphism $`c`$ on the monoid of joint operators,
write $`\pi^c`$ for precomposition of an action $`\pi`$ with $`c`$.
Suppose every admissible irreducible pair module $`J`$ satisfies
$`J\simeq (J^\vee)^c`$. Let $`Y`$ be a pair module isomorphic to $`D^c`$.

**Theorem.** There exists a morphism $`T:X\to Y`$ with greatest proper
kernel and irreducible image. Its image is a Harish-Chandra module
contained in every nonzero submodule of $`Y`$. Every morphism $`X\to Y`$
is a unique scalar multiple of $`T`$.

**Proof.** By the [[node:harish_chandra.monoform_head|quotient theorem]]
there is a simple quotient $`p:X\to J`$ with greatest proper kernel.
It is admissible as a quotient of $`X`$. The composite

$$
 X\xrightarrow{p}J\xrightarrow{\sim}(J^\vee)^c
 \xrightarrow{(p^\vee)^c}D^c\xrightarrow{\sim}Y
$$

has the same kernel as $`p`$ by
[[node:harish_chandra.hom_contragredient|injectivity of the transpose]].
The image is simple and a Harish-Chandra module.
By the [[node:harish_chandra.monoform_socle|socle criterion]], $`Y`$
is monoform and that image is contained in each of its nonzero
submodules. The multiplicity assertion of the quotient theorem
and the [[node:harish_chandra.long_comparison|scalar comparison
argument]] give the final claim. $`\square`$
