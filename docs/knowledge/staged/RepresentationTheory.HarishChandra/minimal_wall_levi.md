---
id: harish_chandra.minimal_wall_levi
title: The parabolic geometry of a simple restricted reflection
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_levi
- harish_chandra.split_levi
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalWallLevi
  declarations:
  - Langlands.HarishChandra.Parabolic.MinimalWallLevi
---

# The parabolic geometry of a simple restricted reflection

**Definition.** Let $`s`$ act on the parameters of the split elements $`Z_y`$ of a minimal Levi. Choose a minimal parabolic $`A`$ with the given nilradical, a minimal Levi with split summand spanned by $`Y_y`$ mapping to $`Z_y`$, and a conjugate parabolic $`B`$ under a compact representative $`k`$ of $`s`$. Require an isomorphism of the parabolic Lie algebras inducing this conjugacy and carrying the nilradicals to each other.

Assume the split summand is orthogonal to $`\mathfrak k`$, some split element acts surjectively on the radical, and $`\rho_A(Y_y)=r(y)`$. For an equation $`\alpha`$ on the split summand choose the larger Levi at this wall as in the definition of [[node:harish_chandra.wall_levi]], with parameter map the inclusion of the split summand. Require $`k`$ to lie in its compact subgroup.
