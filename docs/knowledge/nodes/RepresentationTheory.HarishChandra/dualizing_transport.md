---
id: harish_chandra.dualizing_transport
title: A dualizing automorphism and a monoform contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dualizing_image
- harish_chandra.parabolic_transport
- harish_chandra.comparison_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.DualizingTransport
  declarations:
  - Langlands.HarishChandra.Parabolic.dualizing_of_monoform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A dualizing automorphism and a monoform contragredient

**Theorem.** Let $`V=I_P(E,\nu)`$ be finitely generated with $`E`$ admissible, and let $`D=I_P(E^\vee,-\nu)`$ be monoform. Suppose twisting by a surjective automorphism $`c`$ of the ambient pair sends the restricted dual of each admissible irreducible to the original representation. Assume the pair maps and inducing isomorphism identifying $`(E^\vee)^c`$ with $`E`$ carry the opposite parabolic to $`P`$ and change the sign of $`\nu`$, compatibly with the Levi projections. Then there is a map from $`V`$ to $`I_{\bar P}(E,\nu)`$ with greatest proper kernel and least nonzero image. Its image is simple and is a Harish-Chandra module. The map spans the entire space of morphisms.

**Proof.** The contragredient comparison transfers monoformness from $`D`$ to $`V^\vee`$. Parabolic transport, including transport of the half trace, identifies the twist of $`V^\vee`$ with the opposite induction. The result now follows by applying the dualizing image theorem. $`\square`$
