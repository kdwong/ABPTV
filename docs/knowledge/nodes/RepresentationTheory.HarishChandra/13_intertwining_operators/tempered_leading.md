---
id: unitary_shimura.tempered_leading
title: The lowest ordinary eigenforms of tempered induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_tests
- harish_chandra.leading_quotient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedLeading
  declarations:
  - Langlands.RealCoveringGroups.tempered_leading
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The lowest ordinary eigenforms of tempered induction

**Theorem.** Assume the ordinary tempered criterion and the Bruhat expansion for normalized induction $`D`$ with grading $`A`$. Let $`q`$ be evaluation and let $`\mathrm{Re}\chi=\ell(\rho_m-\xi)`$. Every ordinary eigenform on $`D/\mathfrak n_0D`$ at a weight in $`\chi-\mathbb R_{\ge0}`$ factors through $`q`$.

**Proof.** The finite dimension of the Levi algebra ensures that the span of the inducing root actions is finite dimensional. The Lie relations imply the commutator identities in the tempered weight estimate. It gives the strict real bound for each shifted summand. The kernel of evaluation is stable under $`A`$ by Levi covariance. The filtration argument for torsion functionals therefore gives an individual polynomial nonvanishing on the indicated ray. Apply the eigenform criterion to that polynomial. $`\square`$
