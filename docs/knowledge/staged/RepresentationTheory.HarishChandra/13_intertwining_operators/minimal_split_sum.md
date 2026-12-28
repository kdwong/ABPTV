---
id: unitary_shimura.minimal_split_sum
title: The minimal sum for either sign of the split embedding
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_presentation
- unitary_shimura.chamber_coordinates
- unitary_shimura.split_cartan
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalSplitSum
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.minimal_split_sum
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.minimal_split_sum
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.split_in_derived
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.split_in_derived
---

# The minimal sum for either sign of the split embedding

**Proposition.** Suppose $`D`$ spans the minimal radical of the
Cartan presentation $`C`$. Suppose its split directions belong to the complex span
$`\mathfrak a_{\mathbb C}`$ of $`A`$. Then

$$
 \langle D\rangle_{\mathbb C}+\mathfrak a_{\mathbb C}+\mathfrak k
 =\mathfrak g.
$$

If $`A`$ is the split embedding of $`C`$, its image lies in the derived
ideal of $`\mathfrak g`$.

**Proof.** Expand the two entries in a split coordinate as the sum
of a real coordinate and $`i`$ times a real coordinate. Both belong
to $`\mathfrak a_{\mathbb C}`$, so the sum follows from the given
minimal decomposition. For the last assertion the split embedding
factors through the specified semisimple algebra. The image of a
perfect Lie algebra lies in the derived ideal. $`\square`$
