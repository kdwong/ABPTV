---
id: harish_chandra.induced_at_wall
title: Induction of a regular opposite operator from the wall Levi
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_stage
- harish_chandra.line_value
- harish_chandra.is_compact_family
- harish_chandra.parabolic_stage
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.InducedAtWall
  declarations:
  - Langlands.HarishChandra.Parabolic.WallStage.Induces
---

# Induction of a regular opposite operator from the wall Levi

**Definition.** Fix two parabolics obtained by inverse image
from opposite parabolics in the Levi $`L'`$ of a common larger
parabolic. Let $`\alpha`$ be their wall coordinate. Fix compact
realizations of the direct families with evaluations $`v,v'`$.

An intertwiner $`U`$ at $`x`$ is **induced at the wall** if there
are normalized compact realizations of the two inner families in
$`L'`$ with common compact section space and evaluation $`e`$, and
outer normalized realizations with evaluations $`r,q`$, satisfying

$$
 er=v,\qquad eq=v',\qquad qU=Tr .
$$

Here $`T`$ is a nonzero regular specialization at $`\alpha(x)`$
of the inner opposite intertwining family on the parameter
line. The inner character varies in this one coordinate, and
both outer families have the same outside twist. For fixed
$`r,q`$, the identity determines $`T`$ uniquely since $`r`$ is onto.
The surjectivity follows from compact reciprocity for the
normalized outer induction.
