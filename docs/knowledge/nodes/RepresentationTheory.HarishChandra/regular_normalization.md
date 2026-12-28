---
id: harish_chandra.regular_normalization
title: A unique scalar normalization relative to the initial parabolic
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_minors
- harish_chandra.regular_specialization
- harish_chandra.eigenform_transport
- harish_chandra.jacquet_pullback
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.RegularNormalization
  declarations:
  - Langlands.HarishChandra.IsRegularSpecialization.normalize
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A unique scalar normalization relative to the initial parabolic

**Proposition.** Consider three families $`V_z,W_z,Z_z`$ with fixed rational admissible compact actions. Assume all three are irreducible for $`z\in S`$ and $`x`$ lies in the Zariski closure of $`S`$. Let $`F:V_x\to W_x`$, $`H:V_x\to Z_x`$, $`T:W_x\to Z_x`$ be regular specializations. Suppose $`H\ne0`$ and the ordinary eigenforms for fixed nilradical operators, grading and weight are nonzero on $`Z_x`$. Suppose $`F`$ and $`T`$ induce injections by pullback.

Then there exists a unique regular specialization $`B:W_x\to Z_x`$ inducing an injection by pullback and satisfying $`BF=H`$.

**Proof.** The map $`TF`$ induces an injection by pullback and is therefore nonzero. By [[node:harish_chandra.regular_minors|proportionality]], $`H=cTF`$ for a nonzero $`c`$. Thus $`B=cT`$ has the required properties. Another such map is $`dB`$ by the same proposition, so $`dH=H`$. Since $`H\ne0`$ one has $`d=1`$. $`\square`$
