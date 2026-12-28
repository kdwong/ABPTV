---
id: unitary_shimura.adjacent_pullback
title: Nonvanishing on the distinguished exponent for an adjacent map
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.cokernel_induction
- harish_chandra.induced_pullback
- unitary_shimura.staged_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.AdjacentPullback
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.adjacent_pullback
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nonvanishing on the distinguished exponent for an adjacent map

**Theorem.** Consider normalized inductions for two successive split parabolic pairs with Levi subgroups $`M\subset L\subset G`$. Write $`Y=I^L(E)`$ for the inner target, where $`E`$ is irreducible, and write $`I^G`$ for the outer induction with invariant character vanishing on the compact Levi algebra. Let $`X\xrightarrow{f}Y\xrightarrow{q}Z\to0`$ be exact with $`f\ne0`$. Fix nilradicals and gradings in $`L`$ and $`G`$, using the transported grading $`a_w`$ in the inner parabolic algebra for each outer Weyl representative $`w`$.

Use the notation and positivity assumptions of [[node:unitary_shimura.staged_weights|the two Bruhat weight formulas]]. Let $`\varepsilon`$ denote evaluation on $`Y`$. Suppose that the following weight filtrations exist.

1. For every $`w`$ positive on $`R`$, the torsion dual of $`Y`$ at $`a_w`$ has initial term annihilating $`\ker\varepsilon`$ and successive real parts in $`S_w`$.
2. For $`E_w`$ the set of exponents of the torsion dual of $`Z`$ at $`a_w`$, the torsion dual of $`I^G(Z)`$ has initial term zero and successive real parts in $`S(E)`$.

Then the pullback of $`I^G(f)`$ on ordinary eigenforms at $`\chi`$ is injective.

**Proof.** For each $`w`$ positive on $`R`$, the strict inner bound and [[node:harish_chandra.cokernel_induction|the quotient proposition]] imply $`\mathrm{Re}\eta<-\mathrm{Re}\chi-\Delta(w)`$ for every $`\eta\in E_w`$. The outer bound gives $`S(E)\subset(-\infty,-\mathrm{Re}\chi)`$. Apply [[node:harish_chandra.induced_pullback|the induced pullback proposition]]. $`\square`$
