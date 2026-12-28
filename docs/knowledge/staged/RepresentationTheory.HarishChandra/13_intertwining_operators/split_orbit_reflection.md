---
id: unitary_shimura.split_orbit_reflection
title: The restricted Weyl orbit of a reflection-stable set of slopes
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_slope_maximum
- unitary_shimura.coroot_dominance
- harish_chandra.complex_dominant
- unitary_shimura.positive_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitOrbitReflection
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.split_orbit_of_reflection
---

# The restricted Weyl orbit of a reflection-stable set of slopes

**Theorem.** Suppose the complex and restricted bases have compatible coroot projections. Let $`\lambda`$ vanish on the compact Cartan directions and restrict to a real dominant weight $`\zeta`$ on the split directions. Let $`Q`$ be any set of functions on the split directions closed under precomposition with simple restricted reflections. Suppose each member of $`Q`$ is the restriction of an element of the complex Weyl orbit of $`\lambda`$ which vanishes on the compact directions. Every member of $`Q`$ is then a restricted Weyl translate of $`\zeta`$.

**Proof.** All functions in $`Q`$ are additive on real split directions. By the preceding maximum lemma a translate $`f'`$ of a specified member is dominant in real part. Lift it to an element $`\beta`$ of the full orbit annihilating compact directions. The coroot projection lemma applies to $`\lambda`$ and to $`\mathrm{Re}\beta`$. Uniqueness in the complex chamber gives $`\beta=\lambda`$. On restriction and inversion of the restricted Weyl element we obtain the assertion. $`\square`$
