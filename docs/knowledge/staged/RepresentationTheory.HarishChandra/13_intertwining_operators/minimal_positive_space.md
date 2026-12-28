---
id: unitary_shimura.minimal_positive_space
title: The Iwasawa radical is the full positive subspace for every interior grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- unitary_shimura.cartan_presentation
- unitary_shimura.graded_minimal_radical
- unitary_shimura.chamber_coordinates
- unitary_shimura.restricted_perturbation
- harish_chandra.positive_part_iwasawa
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalPositiveSpace
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.complex_coordinates
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.complex_coordinates
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.minimal_positive_space
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.minimal_positive_space
---

# The Iwasawa radical is the full positive subspace for every interior grading

For the assertions concerning a Cartan presentation it suffices to retain
only the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]].

**Lemma.** For a Cartan presentation write
$`H(v,w)=eH_0(v,w)`$ for the embedded split coordinates and
$`D(v)=H(v,0)`$. Then $`H(v,w)=D(v)+\mathrm iD(w)`$.

Suppose a Lie automorphism $`\theta`$ fixes the compact Lie algebra
pointwise and reverses $`D`$, and one interior split direction
acts on the given minimal nilradical with strictly positive
eigenvalues. For every interior $`x`$, the image of that nilradical
is the positive subspace of $`\mathrm{ad}D(x)`$.

**Proof.** Complex linearity on the two real parts follows
from the Cartan coordinates in the semisimple summand.
The minimal radical is spanned by vectors of positive
restricted weights, by
[[node:unitary_shimura.graded_minimal_radical|the weight decomposition]].
Every one of those weights is positive at $`x`$, giving one
inclusion. In the Iwasawa sum each $`H(v,w)`$ centralizes
$`D(x)`$ because both lie in the same Cartan algebra, and it is
anti-invariant under $`\theta`$. Apply
[[node:harish_chandra.positive_part_iwasawa|the positive subspace lemma]]
for the opposite inclusion. $`\square`$
