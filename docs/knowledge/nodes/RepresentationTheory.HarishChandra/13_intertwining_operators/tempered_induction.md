---
id: unitary_shimura.tempered_induction
title: The tempered bound for normalized induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_restriction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedInduction
  declarations:
  - Langlands.RealCoveringGroups.tempered_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The tempered bound for normalized induction

**Proposition.** Let $`I`$ be normalized induction, $`A`$ its grading operator, and $`q`$ evaluation at the identity. Assume the hypotheses of the tempered restriction theorem for $`U=\ker q`$, except for stability of $`U`$. Then for $`\mathrm{Re}\chi=x(\rho_m-\xi)`$ some polynomial $`p`$ nonvanishing at each $`\chi-t`$, $`t\ge0`$, satisfies $`p(A)\ker q\subset\mathfrak n I`$.

**Proof.** The grading element belongs to the Levi. By the intertwining property of evaluation its action preserves $`\ker q`$. Apply the tempered restriction theorem. $`\square`$
