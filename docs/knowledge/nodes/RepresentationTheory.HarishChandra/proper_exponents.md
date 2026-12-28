---
id: harish_chandra.proper_exponents
title: The ordinary exponent missing from every proper submodule
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.annihilator_evaluation
- harish_chandra.opposite_exponents
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ProperExponents
  declarations:
  - Langlands.HarishChandra.Jacquet.OppositeExponents.vanish
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The ordinary exponent missing from every proper submodule

Suppose the comparison of opposite ordinary exponents holds at
$`\chi`$ for $`V`$. Assume $`q:V^\vee\to E`$ is equivariant for a
submonoid, has separating translates and has irreducible target.
Assume the lower ray $`\chi-\mathbb R_{\ge0}`$ is excluded on
$`\ker q`$ modulo $`\mathfrak n V^\vee`$. For every proper
submodule $`C`$ there is no nonzero ordinary eigenform at
$`\chi`$ for $`-a`$ on $`C/\bar{\mathfrak n} C`$.

**Proof.** The annihilator of $`C`$ maps onto $`E`$. The quotient
of the finite dual by this annihilator has no exponent in
the indicated ray. The asserted conclusion follows by the
comparison of opposite exponents. $`\square`$
