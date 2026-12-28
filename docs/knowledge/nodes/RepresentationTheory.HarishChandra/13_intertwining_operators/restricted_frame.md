---
id: unitary_shimura.restricted_frame
title: The opposite directions from a single Iwasawa decomposition
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_cone
- unitary_shimura.restricted_lines
- unitary_shimura.restricted_perturbation
- harish_chandra.opposite_frame
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedFrame
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.RestrictedIwasawa.frame
  - Langlands.RealCoveringGroups.StandardIntegral.RestrictedIwasawa.frames
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The opposite directions from a single Iwasawa decomposition

**Theorem.** In restricted Iwasawa coordinates suppose that the
image of $`i`$ spans the same subspace as $`\bar N`$. Then for every
$`x`$ in the open chamber there is an opposite frame with grading
$`A(x)`$. If $`x`$ belongs to a face of the closed chamber and $`y`$
belongs to the open chamber, the same conclusion holds for
$`A(x)+tA(y)`$ for every $`t>0`$.

**Proof.** Apply the compact bound to the grading coefficients
and the adjoint determinant construction to the auxiliary vector
and functional. For each $`X_j`$ use the regular projection formula
with zero constant term. Since $`r_k(X_j)=\delta_{jk}`$, the
determinant of compact coefficients at the identity is one.
All split directions commute and normalize $`\mathrm{span}N`$
by the split weight equations. The degrees of the $`X_j`$ are
$`x(\gamma_j)`$, positive precisely for the vectors of $`\bar N`$.
This gives the required frame. Finally $`x+ty`$ is strictly positive
for every $`t>0`$ and $`A`$ is real linear. $`\square`$
