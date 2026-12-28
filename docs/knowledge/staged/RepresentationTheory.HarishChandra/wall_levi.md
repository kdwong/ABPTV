---
id: harish_chandra.wall_levi
title: The larger Levi at a relative wall
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_direction
- harish_chandra.inverse_parabolic
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallLevi
  declarations:
  - Langlands.HarishChandra.Parabolic.WallLevi
---

# The larger Levi at a relative wall

**Definition.** Let $`M\subset G`$ be the fixed Levi, $`D:\Omega\to\mathfrak m`$ the linear split family and $`\alpha`$ the oriented equation of the wall. A choice of larger Levi at the wall consists of inclusions $`M\xrightarrow{n}L\xrightarrow{j}G`$, a parabolic with Levi $`L`$ and two opposite parabolics of $`L`$ with Levi $`M`$. Their inverse images must be the two given adjacent parabolics of $`G`$, with the original composite Levi inclusion. The compact Lie algebra of $`L`$ and $`\mathfrak l`$ are reductive.

Choose a relative direction $`b`$ as in the definition of a wall direction. Require that $`b`$ grade the inner opposite pair, that the stabilizer of $`n b`$ in $`K_L`$ be $`K_M`$, and that $`K_L`$ fix $`nD(z)-\alpha(z)nb`$ for all $`z`$. Require a subspace $`\mathfrak s`$ with $`\mathfrak l=\mathfrak k_L+\mathfrak s`$ and $`[\mathfrak s,\mathfrak s]\subseteq\mathfrak k_L`$.
