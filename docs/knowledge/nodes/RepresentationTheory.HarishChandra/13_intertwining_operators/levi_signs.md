---
id: unitary_shimura.levi_signs
title: Signs on the roots of the Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_levi_chamber
- unitary_shimura.positive_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviSigns
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.levi_zero
  - Langlands.RealCoveringGroups.StandardIntegral.levi_positive
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Signs on the roots of the Levi

Let $`\xi`$ be zero on the simple coroots indexed by $`J`$ and
positive on the remaining simple coroots. If $`\alpha>0`$
and $`\langle \xi,\alpha^\vee\rangle=0`$, then every element
of $`X_J`$ vanishes on $`\alpha^\vee`$. Moreover, for $`wJ\subset \Delta`$ the root $`w\alpha`$ is positive.

**Proof.** The coroot $`\alpha^\vee`$ belongs to the span of
the simple coroots indexed by $`J`$, proving the first assertion.
Let $`\rho`$ pair to one with every simple coroot. Since
$`w^{-1}\rho-\rho`$ belongs to $`X_J`$, one has
$`\langle\rho,w\alpha^\vee\rangle=\langle\rho,\alpha^\vee\rangle>0`$.
The strict inequality follows from the positive coroot
expansion. Thus $`w\alpha`$ is positive. $`\square`$
