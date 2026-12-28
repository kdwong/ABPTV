---
id: unitary_shimura.vanishing_restrictions
title: Vanishing of complex roots on a restricted face
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_face_zero
- unitary_shimura.restricted_simple_expansion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.VanishingRestrictions
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.vanishing_restrictions
---

# Vanishing of complex roots on a restricted face

**Lemma.** Suppose the real parts of the restrictions of the
simple complex roots are nonnegative on the open restricted
chamber. Suppose also that all complex roots have real values
on the real split Cartan. Let $`x`$ be in the relative interior
of a face of the closed restricted chamber. Every complex root
vanishing at $`x`$ vanishes on the linear span of this face.

**Proof.** Every positive complex root is a nonnegative sum of
simple complex roots. Its real part is therefore nonnegative on
the open restricted chamber. Apply the preceding lemma to this
real linear functional, and use reality to conclude vanishing of
the root itself. For a negative root, apply this argument to its
negative. $`\square`$
