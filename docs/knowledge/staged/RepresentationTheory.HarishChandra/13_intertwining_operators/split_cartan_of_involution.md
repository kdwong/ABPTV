---
id: unitary_shimura.split_cartan_of_involution
title: Split Cartan coordinates from a real symmetric pair
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan
- unitary_shimura.chamber_regular
- unitary_shimura.chamber_involution
- harish_chandra.ambient_cartan_weights
- harish_chandra.compact_negative_stability
- harish_chandra.trace_real_structure
- unitary_shimura.split_fundamental_weights
- unitary_shimura.split_normalizer
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartanOfInvolution
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.split_cartan_of_involution
---

# Split Cartan coordinates from a real symmetric pair

**Theorem.** Let $`C`$ be a Cartan chamber of a reductive
Harish-Chandra pair. Suppose one interior direction grades the
minimal nilradical positively. Fix a compact real form with compact
directions spanning the complex compact Lie algebra. Let $`\theta`$ be
a complex linear involutive Lie automorphism fixing that algebra
pointwise and reversing $`H(x)`$ for all real split directions $`x`$.
Assume a conjugate-linear involutive Lie automorphism fixes all the
translates of $`H(x)`$ by the compact real form. Then there exist split
Cartan coordinates with the given compact real form and
$`A(x)=-H(x)`$. The chosen weights satisfy
$`\langle\omega_i,\alpha_j^\vee\rangle=\delta_{ij}`$.

**Proof.** Take the negative eigenspace of $`\theta`$ as the
noncompact summand and the complex span of $`A`$ as its split
subspace. The preceding regular centralizer theorem supplies both
the fixed algebra and regularity. The negative summand lies in the
derived ideal by the minimal refinement, so its compact stability
follows from the proposition on that eigenspace. Take a simultaneous
eigenbasis for the absolute Cartan in the ambient Lie algebra and
restrict its weights along $`A`$. Take the fundamental weights and
their Killing duals. The Killing form on elements fixed by the real
structure is real because their product of adjoint endomorphisms
commutes with the real structure. Finally the normalizer theorem
shows that its action on the split subspace is a single restricted
Weyl action. Pairing this identity with the Killing duals gives the
required normalizer identities. $`\square`$
