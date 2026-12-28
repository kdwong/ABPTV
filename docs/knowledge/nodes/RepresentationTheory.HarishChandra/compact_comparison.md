---
id: harish_chandra.compact_comparison
title: The Langlands quotient in any two compact realizations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.transfer_line
- harish_chandra.is_compact_family
- harish_chandra.standard_finiteness
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.CompactComparison
  declarations:
  - Langlands.HarishChandra.Parabolic.compact_comparison
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Langlands quotient in any two compact realizations

Let $`V,W`$ be compact realizations of normalized induction
from opposite parabolics with the same inducing module and
parameter. Under the ordinary exponent and leading pairing
hypotheses for the source and the dual target, each nonzero
simultaneous intertwiner $`T:V\to W`$ spans the space of
morphisms, its kernel is the greatest proper submodule, and
its image is irreducible and contained in every nonzero
submodule of the target. Both $`V`$ and the image are
Harish-Chandra modules. Every irreducible quotient of $`V`$
is uniquely isomorphic to the image over $`V`$.

**Proof.** Use the evaluation law to identify both compact
realizations with normalized induction. Transfer the comparison
theorem through these isomorphisms. Admissibility follows
from evaluation. A finite compact span of a vector outside
the greatest proper kernel generates $`V`$. The image is a
quotient. The uniqueness assertion follows from the first
isomorphism theorem. $`\square`$
