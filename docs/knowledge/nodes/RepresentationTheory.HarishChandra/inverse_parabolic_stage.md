---
id: harish_chandra.inverse_parabolic_stage
title: Extension of the character identity to a parabolic inverse image
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inverse_parabolic
- harish_chandra.radical_brackets
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.InverseParabolic
  declarations:
  - Langlands.HarishChandra.Parabolic.IsInverseParabolic.stage
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Extension of the character identity to a parabolic inverse image

**Lemma.** Suppose that $`U`$ is the inverse image of $`B`$ and that $`B`$ and $`B'`$ are opposite for a grading of $`L`$. Let $`n:\mathfrak m\to\mathfrak l`$ be the Levi inclusion. If the characters satisfy $`\xi_z=\eta_z n+\mu_z`$ on $`\mathfrak m`$, then $`\xi_z r_B=\eta_z j_B+\mu_z r_B`$ on $`\mathfrak b`$ for every $`z`$.

**Proof.** The nilradical of $`\mathfrak b`$ is contained in the image of the adjoint action of the grading element. Thus $`\eta_z`$ vanishes there. For every $`Y\in\mathfrak b`$ one has $`\eta_z(j_B Y)=\eta_z(n r_B Y)`$. Substitution gives the assertion. $`\square`$
