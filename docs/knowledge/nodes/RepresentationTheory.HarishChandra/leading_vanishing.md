---
id: harish_chandra.leading_vanishing
title: Vanishing by the ordinary eigenforms for minimal parabolics
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.minimal_evaluation
- harish_chandra.minimal_pairings
- harish_chandra.leading_quotient
- harish_chandra.annihilator_evaluation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LeadingVanishing
  declarations:
  - Langlands.HarishChandra.Parabolic.leading_vanishing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Vanishing by the ordinary eigenforms for minimal parabolics

**Theorem.** Let $`I=I_P(E,\nu)`$ and $`O=I_{\bar P}(E,\nu)`$ with $`E`$ irreducible admissible. Suppose the ordinary opposite exponents of the two minimal nilradicals compare at $`\chi=\rho_P(a)-\nu(a)-\omega`$. Assume $`E`$ has a nonzero quotient by the opposite minimal Levi nilradical. Assume that on $`D=I_P(E^\vee,-\nu)`$ each ordinary eigenform for the minimal nilradical of weight in $`\chi-\mathbb R_{\ge0}`$ factors through evaluation $`q`$. Then every morphism from a proper submodule $`C\subset I`$ to $`O`$ is zero.

**Proof.** A nonzero map would give a nonzero ordinary eigenform on $`C`$ for $`-a`$ of weight $`\chi`$, by evaluation and the opposite trace identity. The comparison gives a nonzero eigenform on $`I^\vee`$ annihilating $`C^\perp`$ and of weight on the indicated ray. Transport it to $`D`$ by contragredience. It annihilates $`\ker q`$ by hypothesis. The nonzero submodule $`C^\perp`$ evaluates onto $`E^\vee`$, so together these subspaces span $`D`$, a contradiction. $`\square`$
