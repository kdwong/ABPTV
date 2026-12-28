---
id: harish_chandra.full_evaluation
title: Descent of an ordinary weight at the inducing slope
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_evaluation
- harish_chandra.ordinary_weight
- harish_chandra.compact_powers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.FullEvaluation
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.full_evaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Descent of an ordinary weight at the inducing slope

Let $`q:V\to E`$ be evaluation at the identity in the compact realization of normalized induction with character $`\nu_z=\nu_0+z\eta`$. Write $`\mathfrak u=\mathfrak n+\mathfrak u_M`$ for the minimal radical. Assume the hypotheses of the split evaluation theorem, finite generation over $`\mathfrak u`$ at every parameter, and $`Z_y=H_y`$ in the embedded Levi.

**Theorem.** If $`c(y)+z\eta(H_y)`$ occurs as an ordinary weight of $`V_z/\mathfrak u V_z`$ for uncountably many $`z`$, then $`c(y)-\nu_0(H_y)-\rho_P(H_y)`$ is an ordinary weight of $`E/\mathfrak u_M E`$.

**Proof.** Each of the forms kills $`\mathfrak n V_z`$. The split evaluation theorem excludes a nonzero restriction to $`\ker q`$ at all but countably many nonzero parameters. Choose one of the remaining parameters and descend the nonzero form by the surjection $`q`$. The identity $`q(\mathfrak u V_z)=\mathfrak u_M E`$ gives the vanishing on the Levi radical. The normalized parabolic action gives the asserted weight after cancellation of the two slope terms. $`\square`$
