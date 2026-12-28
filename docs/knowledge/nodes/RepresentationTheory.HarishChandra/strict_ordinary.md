---
id: harish_chandra.strict_ordinary
title: From a bound on ordinary weights to a strict relative list
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_list
- harish_chandra.cartan_refinement
- harish_chandra.positive_tests
- harish_chandra.ordinary_weight
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.StrictOrdinary
  declarations:
  - Langlands.HarishChandra.Jacquet.IsCartanRefinement.strict_ordinary
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# From a bound on ordinary weights to a strict relative list

**Proposition.** Let a Cartan refinement and a family of Lie actions on $`V`$ be given. Let $`U`$ be stable under the minimal nilpotent algebra and the split directions. Suppose the minimal nilpotent algebra is spanned by simultaneous split root vectors with a countable set of labels, and all their weights are nonnegative real on the distinguished grading. Under the hypotheses of the strict relative list theorem on ordinary weights and on the evaluation slope, the relative ordinary exponents lie generically in a countable family of affine functions with strictly larger real constant term.

**Proof.** The Cartan transposes commute, and their brackets with the nilpotent generators belong to the same nilpotent algebra. Apply the given Lie actions to the spanning and commutator identities. The strict relative list theorem applies. Retain the pairs of coefficients satisfying strictness in the image of the countable product of the set of ordinary indices with the set of finite lists of root labels. $`\square`$
