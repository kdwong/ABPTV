---
id: harish_chandra.evaluation_cartan
title: An affine Cartan form obtained from evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.refined_ordinary
- harish_chandra.compact_powers
- harish_chandra.positive_tests
- harish_chandra.exact_radical
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.EvaluationCartan
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.positive_slope
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.evaluation_difference
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.evaluation_cartan
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An affine Cartan form obtained from evaluation

**Proposition.** Suppose $`\nu_z`$ is an affine family with slope $`\eta`$ on the parabolic. Let the derived Cartan and positive algebra of a Cartan refinement lie in this parabolic. Suppose evaluation $`q`$ is onto, the minimal Levi coinvariants are nonzero, and the induction is finitely generated over the minimal nilradical at $`0`$. Then there exist a nonzero form $`f`$ factoring through $`q`$ and a Cartan weight $`\psi`$ such that at every $`z`$ the form annihilates the positive algebra applied to the induction and has Cartan weight $`\psi+z\eta|_{\mathfrak t}`$.

**Proof.** Pull a nonzero ordinary form on the inducing space back by evaluation. At zero apply Cartan refinement with no prescribed split weights and require vanishing on $`\ker q`$. The resulting nonzero form continues to factor through $`q`$. On the parabolic the difference of the infinitesimal actions at $`z`$ and $`0`$ is $`z\eta`$ modulo $`\ker q`$. The slope vanishes on the positive algebra since every positive root vector is a bracket of two elements of the parabolic. $`\square`$
