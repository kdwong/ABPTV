---
id: unitary_shimura.root_iwasawa
title: A common integral Iwasawa grading of a standard Levi and the ambient algebra
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.root_height
- unitary_shimura.root_levi_centre
- unitary_shimura.minimal_relative_weights
- unitary_shimura.chamber_involution
- harish_chandra.positive_iwasawa
- harish_chandra.levi_positive_iwasawa
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RootIwasawa
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.root_iwasawa
---

# A common integral Iwasawa grading of a standard Levi and the ambient algebra

**Theorem.** Let a compatible Cartan refinement for a pair of opposite parabolic splittings have a Cartan involution and one positive grading of the given minimal radical. Assume the ambient Lie algebra is reductive. The ambient Lie algebra and its Levi admit the infinitesimal Iwasawa decompositions for the given radicals and split subspaces. One element $`T`$ in the complexified split subspace of the Levi gives both integral gradings, with ambient element $`eT`$. The split subspace of the Levi normalizes its positive radical.

**Proof.** Choose $`T`$ by the height construction. The simultaneous restricted weights on the ambient algebra restrict to the Levi because the latter is the centralizer of the parabolic grading. In the ambient algebra the negative eigenspace of the involution lies in the derived algebra, so its intersection with the centre vanishes. In the Levi the negative centre is fixed pointwise by the compact Levi group. The positive space at $`eT`$ is the prescribed minimal radical, hence the given sum and its Levi projection are the required sums. Apply the integral Iwasawa construction to both algebras. $`\square`$
