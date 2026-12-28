---
id: unitary_shimura.chamber_centre
title: The split face lies in the centre of the inducing Lie algebra
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.vanishing_restrictions
- harish_chandra.root_centralizers
- unitary_shimura.chamber_coordinates
- unitary_shimura.restricted_perturbation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCentre
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.central
---

# The split face lies in the centre of the inducing Lie algebra

**Proposition.** Assume the grading $`a`$ centralizes the inducing
Lie algebra $`\mathfrak l`$. If $`y`$ vanishes on the simple Levi
roots, the split element $`H_y`$ is central in $`\mathfrak l`$.

**Proof.** In a compatible system of positive roots the restriction
of a simple complex root is zero or a nonnegative multiple of a
positive restricted root. The preceding lemma therefore applies
to the chamber containing the grading. In the semisimple ideal
every element commuting with $`a`$ commutes with $`H_y`$ by the
inclusion of centralizers for Cartan elements. A complementary
summand centralizes the entire ideal, so the same holds in the
ambient Lie algebra. Apply this assertion to the image of
$`\mathfrak l`$ and use injectivity of the Levi inclusion. $`\square`$
