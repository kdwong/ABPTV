---
id: harish_chandra.minimal_wall
title: A simple change of minimal parabolic
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_levi
- harish_chandra.wall_stage
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalWall
  declarations:
  - Langlands.HarishChandra.Parabolic.MinimalWall
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A simple change of minimal parabolic

**Definition.** Fix the inclusion $`i`$ of a minimal radical, the elements $`Z_y`$ of the complex split summand, its half trace $`r(y)`$ and a transformation $`s`$ of the indices. A minimal wall consists of the following data.

1. Two parabolic splittings $`A,A'`$ with common minimal Levi, its compact part $`C`$ and a parametrization $`Y_y`$ of the split summand mapping to $`Z_y`$. The radical of $`A`$ equals $`i(\mathfrak u)`$.
2. An element $`k\in K`$ carrying $`Z_y`$ to $`Z_{sy}`$ and the radical of $`A`$ into the radical of $`A'`$. The half traces vanish on the respective radicals and satisfy $`\rho_A(Y_y)=\rho_{A'}(Y_{sy})=r(y)`$.
3. A family $`\nu`$ of characters of the minimal Levi trivial on the compact part and a wall stage with coordinate $`L`$. For any linear forms $`c,b`$ on $`\mathfrak g`$ for which $`b(Z_{sy})\ne b(Z_y)`$ for some $`y`$, there are $`x,v`$ in the parameter space with $`L(v)\ne0`$ such that

$$
  \nu(x+zv)(Y_y)+r(y)=c(Z_y)+zb(Z_y)
$$

for all $`y`$ and $`z`$.
