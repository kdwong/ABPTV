---
id: unitary_shimura.rank_one_specialization
title: An adjacent step from an inner opposite operator
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.adjacent_pullback
- unitary_shimura.staged_weights
- harish_chandra.compact_quotient
- harish_chandra.regular_adjacent
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RankOneSpecialization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.rank_one_specialization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An adjacent step from an inner opposite operator

Use the weights and positivity hypotheses for the two stages of
induction in [[node:unitary_shimura.staged_weights]]. Suppose the
inner target is compact induction in the intermediate Levi, in
the sense of the compact realization of normalized parabolic
induction, and the original inducing module is irreducible. Let
$`f`$ be a nonzero inner intertwiner obtained by regular specialization.
Give its cokernel the quotient actions. Suppose the ambient source
and target are realized by outer induction from the inner source and
target. Assume finite compact multiplicities of the ambient target.

**Theorem.** Suppose the weight filtrations hold for the inner target
relative to the kernel of inner evaluation and for the outer
induction of the inner cokernel. Then the induced morphism in the
given compact realizations is a regular specialization and its
transpose is injective on the indicated ordinary eigenforms.

**Proof.** A nonzero image evaluates onto the original inducing
module. Hence the estimate for quotients of compact sections
bounds the exponents in the inner cokernel. Apply the strict
inequalities for the two stages to exclude the given weight from
the outer induction of this cokernel. Exactness of normalized
induction implies the asserted injectivity for the canonical
induction. Transport by the compact evaluations and use regularity
of the induced family. $`\square`$
