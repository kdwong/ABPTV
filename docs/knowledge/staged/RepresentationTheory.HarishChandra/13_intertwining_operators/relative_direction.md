---
id: unitary_shimura.relative_direction
title: Restriction of a root to the inducing directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.all_coroot_metric
- unitary_shimura.relative_walls
- unitary_shimura.levi_signs
- unitary_shimura.inducing_direction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeDirection
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.relative_direction
---

# Restriction of a root to the inducing directions

**Lemma.** Let $`\xi`$ be positive off the Levi with simple system
$`J`$ and zero on $`J`$. Let $`\alpha`$ be a positive restricted root
and $`c\in\mathbb R^\times`$. The linear functional on the relative
parameter space given by

$$
\mu\longmapsto c(B\mu)(\alpha)
$$

is either zero or a nonzero multiple of the normalized relative
form of $`\alpha`$.

**Proof.** Its value equals
$`2c\langle\mu,\alpha^\vee\rangle/d_\alpha`$ by the metric identity.
The coroot pairing with $`\xi`$ is nonnegative. If it is zero, the
Levi vanishing theorem gives zero for the pairing with every
relative parameter. Otherwise divide the pairing with $`\mu`$ by
the positive pairing with $`\xi`$ and absorb the latter in the
scalar. $`\square`$
