---
id: harish_chandra.frame_estimates
title: The three estimates for regular averages
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_frame
- harish_chandra.graph_growth
- harish_chandra.graph_frame
- harish_chandra.compact_accretive
- harish_chandra.compact_approximation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RegularFrame
  declarations:
  - Langlands.HarishChandra.Jacquet.RegularFrame.estimates
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The three estimates for regular averages

**Theorem.** Assume the regular frame conditions on $`F,A,(B_i)`$ in a complex algebra of finite type. Assume the compact direction condition and suppose the restricted coordinates separate points and are closed under conjugation. Let $`p(v)=\Vert r(F_v)\Vert_\infty`$ and let $`P`$ be the associated graph seminorm. Suppose $`B_i A=(A+\alpha_i)B_i`$. For a Borel probability measure positive on nonempty open sets let $`m`$ be integration after restriction. Then $`A`$ is accretive for $`p`$, the powers of $`A`$ satisfy the common radius condition for $`P`$, and the evaluation $`q(v)=r(F_v)(e)`$ is approximable by the forms $`m(hF_v)`$ to arbitrary accuracy bounded by a multiple of $`P`$.

**Proof.** Use the compact maximum principle for the first assertion and the affine algebra growth theorem in the graph seminorm for the second. The adjugate identity for the frame gives the common oscillation estimate. The compact approximation theorem gives the third assertion. $`\square`$
