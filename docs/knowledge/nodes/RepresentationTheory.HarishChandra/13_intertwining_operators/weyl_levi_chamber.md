---
id: unitary_shimura.weyl_levi_chamber
title: A chamber point for a Weyl translate of a standard Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.positive_parameter
- unitary_shimura.relative_long_element
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylLeviChamber
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.leviSpace
  - Langlands.RealCoveringGroups.StandardIntegral.mem_leviSpace
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_chamber_point
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A chamber point for a Weyl translate of a standard Levi

Let $`J`$ be a subset of the simple roots $`\Delta`$ and
$`X_J\subset X`$ the simultaneous kernel of their coroots.
Take $`\xi\in X_J`$. If $`wJ\subset\Delta`$ there is $`y\in X_J`$
such that for all roots $`\alpha`$ with
$`\langle\xi,\alpha^\vee\rangle>0`$, the pairing
$`\langle y,\alpha^\vee\rangle`$ is nonzero and is negative
exactly when $`w\alpha`$ is negative.

**Proof.** Take $`\delta`$ with simple coroot evaluations equal
to the absolute values of those of $`w\xi`$. Then $`\delta-w\xi`$
and $`\delta+w\xi`$ are dominant. Put $`y=w^{-1}\delta`$.
For $`\alpha\in J`$, the root $`w\alpha`$ is simple and its
coroot pairs to zero with $`w\xi`$, hence also with $`\delta`$.
Thus $`y\in X_J`$. If $`w\alpha`$ is positive, dominance of
$`\delta-w\xi`$ gives
$`\langle y,\alpha^\vee\rangle\ge\langle\xi,\alpha^\vee\rangle`$.
If it is negative, dominance of $`\delta+w\xi`$ applied to
$`-w\alpha`$ gives
$`\langle y,\alpha^\vee\rangle\le-\langle\xi,\alpha^\vee\rangle`$.
These are the required signs. $`\square`$
