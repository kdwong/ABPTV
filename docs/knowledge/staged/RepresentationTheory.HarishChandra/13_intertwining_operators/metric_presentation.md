---
id: unitary_shimura.metric_presentation
title: The grading dual to the real inducing character
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.presentation_opposition
- unitary_shimura.inducing_direction
- unitary_shimura.chamber_metric
- unitary_shimura.presentation_fixed_face
- harish_chandra.opposite_graph
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.MetricPresentation
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.metric_face
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.metric_presentation
---

# The grading dual to the real inducing character

## Statement

Let $`C`$ be a Cartan presentation for an opposite pair of splittings with grading $`a`$. Assume that a Lie algebra automorphism negates the real split directions. Let $`\xi`$ be any real weight vanishing on the simple Levi coroots and strictly positive on the other simple coroots. The Killing dual $`x_\xi`$ of $`\xi`$ lies in the same relatively open face as the coordinate of $`a`$. Replacing $`a`$ by the image of $`x_\xi`$ under the real split map preserves the opposite pair, the compact stabilizer, and the Cartan presentation with its split coordinates and inducing directions. Any other pair of splittings opposite for the new grading is opposite for the original grading.

## Proof

**Proof.** For each simple root $`\alpha`$ the metric identity gives

$$
 2\langle \xi,\alpha^\vee\rangle=d_\alpha\alpha(x_\xi),
 \qquad d_\alpha>0.
$$

Thus $`x_\xi`$ satisfies the required inequalities and vanishing relations. Independence of opposition and pointwise fixation of the face in both directions prove the assertions concerning the parabolics and stabilizers. Each span of positive directions for the initial splitting equals the image of the kernel of the same Levi projection. Hence replacing the grading preserves the prescribed span of the minimal radical. All remaining Cartan data, including the Killing duality, are unchanged. $`\square`$
