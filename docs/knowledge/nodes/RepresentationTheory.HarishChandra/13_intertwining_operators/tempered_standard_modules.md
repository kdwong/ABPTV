---
id: unitary_shimura.tempered_standard_modules
title: Standard operators under the ordinary tempered criterion
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_induction
- unitary_shimura.standard_modules
- harish_chandra.parabolic_pairing
- harish_chandra.bidual_estimate
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.TemperedStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.tempered_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Standard operators under the ordinary tempered criterion

**Theorem.** Retain the induction, chamber, and finite generation hypotheses of the theorem on standard modules. Replace its four exponent hypotheses as follows. The real inducing character and half trace pair with the grading as $`\xi`$ and $`\rho_m`$ do with $`x`$. The grading acts on $`E`$ by an imaginary scalar. Assume the hypotheses of the tempered induction estimate on $`I_P(E^\vee,-\nu)`$ and $`I_{\bar P}(E,\nu)`$, using the opposite grading and opposite positive system in the second case. Assume the hypotheses of the parabolic pairing theorem for all submodules of $`I_P(E,\nu)`$ and $`I_{\bar P}(E^\vee,-\nu)`$. Then the same conclusions hold. In particular the standard operators admit the reduced Weyl product formula, and the long operator has the unique simple quotient as its image.

**Proof.** The two distinguished exponents have equal real part $`x(\rho_m-\xi)`$ by the opposite trace identity. Apply the tempered induction estimate twice. Transfer the second bound to the induction with inducing space $`E^{\vee\vee}`$ by admissibility and naturality of evaluation. The two ordinary comparisons follow from the assumed pairings. The standard module theorem now applies. $`\square`$
