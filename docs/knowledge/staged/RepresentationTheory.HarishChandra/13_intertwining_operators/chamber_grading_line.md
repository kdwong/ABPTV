---
id: unitary_shimura.chamber_grading_line
title: The affine character line of a parabolic grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_stabilizer
- harish_chandra.grading_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberGradingLine
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.grading_line
---

# The affine character line of a parabolic grading

**Lemma.** Let $`a`$ be a parabolic grading in a compatible split Cartan, with compact centralizer equal to the compact Levi. Suppose that $`\mu`$ is affine in its parameter and that $`\mu(w)-\mu(0)`$ is the restriction of the Killing form against $`a`$. Then $`t\mapsto\mu(tw)`$ is a grading line.

**Proof.** For each $`Y`$ the difference $`\mu(z)(Y)-\mu(0)(Y)`$ is a linear function $`b_Y(z)`$. On the indicated line this is $`t b_Y(w)`$, with the specified slope. The compact orthogonality, stabilizer and symmetric decomposition are those of the compact centralizer lemma. $`\square`$
