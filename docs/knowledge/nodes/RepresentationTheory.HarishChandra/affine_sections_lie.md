---
id: harish_chandra.affine_sections_lie
title: Affine Lie actions on vector polynomials
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.vector_polynomial
- harish_chandra.parameter_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineSectionsLie
  declarations:
  - Langlands.HarishChandra.Jacquet.polynomial_countable
  - Langlands.HarishChandra.Jacquet.affine_action
  - Langlands.HarishChandra.Jacquet.commutes_parameter
  - Langlands.HarishChandra.Jacquet.affine_grading
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Affine Lie actions on vector polynomials

**Lemma.** If $`V`$ is countably spanned, $`V[z]`$ is countably spanned. An affine family of Lie actions $`\sigma_z`$ induces a Lie action on $`V[z]`$ by pointwise application. Each lifted operator commutes with multiplication by $`z`$. The same holds for the lift of an affine family of grading operators. If the weight of each member of a fixed spanning family is independent of $`z`$, these same commutator identities hold on $`V[z]`$.

**Proof.** Multiply a countable spanning set by all nonnegative powers of $`z`$. Each affine operator acts pointwise by the evaluation lemma. Evaluating at every point proves the Lie bracket, linearity, scalar commutation and grading identities. $`\square`$
