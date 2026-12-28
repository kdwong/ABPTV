---
id: unitary_shimura.inducing_weights
title: All relative weights of the inducing family
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.relative_direction
- unitary_shimura.minimal_radicals_span
- unitary_shimura.restricted_iwasawa
- harish_chandra.relative_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingWeights
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.inducing_weights
---

# All relative weights of the inducing family

**Theorem.** Fix a pair of Cartan refinements in opposite split
coordinates, and restricted Iwasawa coordinates with the same
minimal nilradical spans. Suppose that the ambient Lie algebra is
reductive. For $`\xi`$ positive off the Levi and zero on it, write
$`D(\mu)=e(J(\mu))`$ for the image of the real inducing direction.
The relative weights of $`D`$ lie on the lines of the normalized
relative forms associated to $`\xi`$.

**Proof.** The two minimal nilradicals and the simultaneous split
centralizer span. The latter has weight zero. In the first two
summands the homogeneous generators have split weights of the form
$`c\alpha`$ with $`\alpha`$ positive and $`c`$ a nonzero real number
of either sign. On $`D(\mu)`$ these weights evaluate, up to the
convention for the sign of the split coordinates, as
$`c(B\mu)(\alpha)`$. The restriction lemma gives precisely the
claimed alternatives. $`\square`$
