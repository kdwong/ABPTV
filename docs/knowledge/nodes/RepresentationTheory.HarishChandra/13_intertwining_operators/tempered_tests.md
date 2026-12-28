---
id: unitary_shimura.tempered_tests
title: The minimal torsion estimate for normalized induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.shifted_levi_bound
- harish_chandra.jacquet_tests
- unitary_shimura.tempered_exponents
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedTests
  declarations:
  - Langlands.RealCoveringGroups.tempered_tests
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The minimal torsion estimate for normalized induction

**Theorem.** Under the ordinary tempered criterion on the inducing module, finite dimensionality of its first minimal Levi quotient, the root conditions and the minimal Bruhat expansion, put $`\mathrm{Re}\chi=x(\rho_m-\xi)`$. Then on the induction $`D`$ every minimal torsion form $`f`$ admits a polynomial $`p`$ such that $`p(\chi-r)\ne 0`$ for $`r\ge 0`$ and $`f(p(a)\ker q)=0`$, where $`q`$ denotes evaluation. The polynomial is allowed to depend on $`f`$.

**Proof.** Each successive Bruhat quotient above evaluation is spanned by generalized eigenvectors of the contragredient grading of real weight strictly below $`-\mathrm{Re}\chi`$ by the shifted Levi bound. The kernel of evaluation is stable under the grading. The polynomial annihilator lemma for a filtration therefore applies. $`\square`$
