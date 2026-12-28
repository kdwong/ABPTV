---
id: harish_chandra.split_evaluation
title: Generic exclusion at the inducing weight on the evaluation kernel
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_evaluation
- harish_chandra.exact_radical
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.SplitEvaluation
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.affine_character_value
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.split_evaluation
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.relative_evaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generic exclusion at the inducing weight on the evaluation kernel

**Theorem.** In the setting of generic separation at the evaluation slope, suppose $`\mathfrak g`$ is the sum of the compact algebra, the image of $`i:\mathfrak u\to\mathfrak g`$ and the given split directions $`B_y`$ in the parabolic normalizing $`i\mathfrak u`$. Suppose the radical is positively graded by $`a`$. For fixed $`c`$ the parameters admitting a relative ordinary form of weight $`c(y)+z\eta(B_y)`$ which annihilates the radical on the whole space form a countable set. If $`a`$ is among the split directions, acts by $`\omega`$ on the inducing representation, and $`c(a)=\nu_0(a)+\rho_P(a)+\omega`$, then the assertion holds for all relative ordinary forms with this weight.

**Proof.** For each element of the form $`Y=B_y+iX`$ fix one such expression. Its weight is $`c(y)+z\eta(Y)`$, since the slope kills $`i\mathfrak u`$. The sums normalize this algebra and lie in the parabolic. Apply generic separation. In the second assertion linearity gives $`\nu_z(a)=\nu_0(a)+z\eta(a)`$ and hence the exact radical lemma applies. $`\square`$
