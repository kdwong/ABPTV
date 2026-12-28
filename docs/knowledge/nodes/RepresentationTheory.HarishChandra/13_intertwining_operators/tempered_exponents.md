---
id: unitary_shimura.tempered_exponents
title: Tempered exponents and the torsion dual of the Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_exponent
- harish_chandra.common_eigenform
- harish_chandra.torsion_weight
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedExponents
  declarations:
  - Langlands.RealCoveringGroups.HasTemperedExponents
  - Langlands.RealCoveringGroups.HasTemperedExponents.torsion_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Tempered exponents and the torsion dual of the Levi

**Definition.** Let $`H_y`$ be the split operators indexed by linear forms $`y`$ on the real root space. Let $`\mathcal N`$ consist of positive Levi root operators, allowing positive multiples of indivisible roots and let $`\rho_M`$ be the Levi half sum. The ordinary tempered exponent criterion means that each simultaneous eigenform on $`E/\mathcal N E`$ has real weight $`\rho_M+\sum_{i\in J}c_i\alpha_i`$ with $`c_i\ge0`$.

**Proposition.** Assume this criterion, commutativity of the split action, the positive Levi root relations and finite-dimensionality of $`E/\mathcal N E`$. Let $`w`$ carry every positive Levi root to a positive root, and let $`x`$ be nonnegative on the positive roots. Suppose $`0\ne f`$ in the full-dual torsion has generalized weight $`\mu`$ for $`-H_{x\circ w}^t`$. Then $`\mathrm{Re}\mu\le -x(w\rho_M)`$.

**Proof.** The operators in $`\mathcal N`$ have nonnegative degrees for $`H_{x\circ w}`$. The theorem on torsion weights gives an ordinary weight at most $`-\mathrm{Re}\mu`$ in real part. Extend it to a joint weight. Evaluating the tempered criterion at $`x\circ w`$ gives the lower bound $`x(w\rho_M)`$ since all $`w\alpha_i`$ are positive for $`i\in J`$. $`\square`$
