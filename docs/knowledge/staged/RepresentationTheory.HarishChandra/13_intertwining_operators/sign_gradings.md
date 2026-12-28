---
id: unitary_shimura.sign_gradings
title: Existence and independence of chamber gradings
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.regular_parabolic
- harish_chandra.relative_centralizers
- unitary_shimura.relative_chambers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SignGradings
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.grading_in_chamber
  - Langlands.RealCoveringGroups.StandardIntegral.exists_chamber_splittings
  - Langlands.RealCoveringGroups.StandardIntegral.chamber_opposition
---

# Existence and independence of chamber gradings

**Theorem.** Let $`D=e_0J`$ have relative weights on the lines
of a finite real arrangement $`(\gamma_i)`$. A parabolic splitting
graded by $`J(x)`$ at a regular point $`x`$ is graded by $`J(y)`$ at
every other regular point $`y`$ of the same chamber.

Suppose $`J`$ takes values in the compact-fixed centre of the
Levi, and opposite parabolics of degree $`J(o)`$ are given at a
regular point $`o`$. If a Cartan involution with the prescribed
fixed algebra reverses $`D`$, one can choose a splitting on a Lie
subalgebra of $`\mathfrak g`$ for every chamber, graded by a point
of that chamber. For any family so graded, each splitting has an
opposite in the family.

**Proof.** Two regular points of the same chamber have the same
strict signs, hence the same positive summand. The graded graph
is therefore unchanged. Choose a regular point in each chamber
and apply the existence theorem for regular parameters. For
the last assertion, if $`x`$ grades a chosen splitting then
$`-x`$ lies in a chamber of the arrangement. The splitting of that
chamber is graded by $`-J(x)`$. All regular centralizers equal
the original Levi, hence the two graded graphs give opposite
splittings. $`\square`$
