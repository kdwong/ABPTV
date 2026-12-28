---
id: classical_and_exceptional_groups.split_unit_quadrics
title: Path connectedness of the two unit quadrics
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SplitUnitQuadrics
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.isPathConnected_positive_unit_quadric
  - Langlands.ClassicalAndExceptionalGroups.isPathConnected_negative_unit_quadric
verification:
  alignment: pending
---

# Path connectedness of the two unit quadrics

**Proposition.** Let $`I`$ and $`J`$ be finite sets and let
$`q(x,y)=\Vert x\Vert^2-\Vert y\Vert^2`$ on $`\mathbb R^I\times\mathbb R^J`$, where the
norms are Euclidean. The quadric $`q^{-1}(1)`$ is path connected if
$`|I|\ge 2`$. The quadric $`q^{-1}(-1)`$ is path connected if $`|J|\ge 2`$.

**Proof.** The map

$$
(u,y)\longmapsto \bigl(\sqrt{1+\Vert y\Vert^2}\thinspace u,y\bigr)
$$

from the unit sphere in $`\mathbb R^I`$ times $`\mathbb R^J`$ onto
$`q^{-1}(1)`$ is continuous and surjective. Its domain is path
connected for $`|I|\ge 2`$. Exchanging $`I`$ and $`J`$ and replacing $`q`$
by $`-q`$ gives the second assertion. $`\square`$
