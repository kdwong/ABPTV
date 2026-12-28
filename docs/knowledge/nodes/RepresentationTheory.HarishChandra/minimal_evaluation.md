---
id: harish_chandra.minimal_evaluation
title: The minimal ordinary exponent for a nonzero map to induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.submodule_eigenform
- harish_chandra.evaluation_submodule
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.MinimalEvaluation
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.action_root
  - Langlands.HarishChandra.Parabolic.Splitting.minimal_eigenform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The minimal ordinary exponent for a nonzero map to induction

**Lemma.** Let $`E`$ be irreducible, let $`M`$ be a set of nonzero Levi root vectors, and suppose $`E/ME\ne0`$. If the grading $`a`$ acts on $`E`$ by $`\omega`$, every nonzero morphism $`V\to I_P(E,\nu)`$ gives a nonzero eigenform for $`a`$ on $`V/(\mathfrak n V+MV)`$ of weight $`\nu(a)+\rho_P(a)+\omega`$.

**Proof.** Both twisting characters vanish on nonzero root spaces of the Levi, since characters vanish on brackets. Evaluation maps the image onto $`E`$ by separation and Levi irreducibility. Follow evaluation by a nonzero functional on $`E/ME`$. This composite is nonzero, kills both nilradicals, and has the stated weight by the normalized evaluation formula. $`\square`$
