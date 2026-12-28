---
id: unitary_shimura.minimal_radicals_span
title: The restricted decomposition for two opposite minimal refinements
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.minimal_split_sum
- unitary_shimura.split_radical_sum
- unitary_shimura.restricted_iwasawa_roots
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalRadicalsSpan
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.minimal_radicals_span
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.restricted_iwasawa_of_sums
---

# The restricted decomposition for two opposite minimal refinements

**Theorem.** Suppose that the ambient algebra is reductive and that
the minimal refinements $`C,F`$ have split coordinates $`-A,A`$.
Suppose their radicals are spanned by families $`M,N`$ of negative
and positive restricted weight vectors relative to $`A`$, respectively.
Then $`N,M`$ and the split centralizer span the ambient algebra.
If in addition the weights in the split coordinates are fundamental
and the real involution fixes the compact generators and all compact
conjugates of the split directions, then the complete restricted
Iwasawa coordinates exist after changing compact directions. The
positive generating set is $`N`$, and the negative generating set has
the same span as $`M`$.

**Proof.** Both minimal sums follow by the complex extension of the
split coordinates. The direction $`A(y)`$ belongs to the image of the
semisimple algebra in the refinement $`F`$, hence to the derived ideal.
Apply the [[node:unitary_shimura.split_radical_sum|spanning theorem]]
and then the [[node:unitary_shimura.restricted_iwasawa_roots|construction
from the restricted root spaces]]. $`\square`$
