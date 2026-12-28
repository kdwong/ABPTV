---
id: harish_chandra.ordinary_vanishing
title: Vanishing of morphisms to the opposite induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.submodule_eigenform
- harish_chandra.proper_exponents
- harish_chandra.jacquet_evaluation
- harish_chandra.dual_simplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.OrdinaryVanishing
  declarations:
  - Langlands.HarishChandra.Parabolic.ordinary_vanishing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Vanishing of morphisms to the opposite induction

Let $`V=I_P(E,\nu)`$ and $`W=I_{\bar P}(E,\nu)`$ with irreducible
admissible $`E`$ and opposite grading elements $`a,-a`$. Suppose
the lower ray exclusion for the evaluation on $`V^\vee`$ and
the comparison of opposite ordinary exponents on $`V`$ hold
at $`\chi=\rho_P(a)-\nu(a)-\omega_E(a)`$. Then
$`\mathrm{Hom}(C,W)=0`$ for every proper submodule
$`C\subset V`$.

**Proof.** The normalized evaluation of the finite dual has
irreducible target and separating translates. The theorem on
proper submodules excludes $`\chi`$ at $`-a`$ for each $`C`$.
A nonzero morphism to $`W`$ gives this very eigenform, since
$`\nu(-a)+\rho_{\bar P}(-a)+\omega_E(-a)=\chi`$. $`\square`$
