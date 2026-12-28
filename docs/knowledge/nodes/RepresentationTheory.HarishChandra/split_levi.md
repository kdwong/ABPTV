---
id: harish_chandra.split_levi
title: The compact and split summands of a minimal Levi algebra
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_embedding
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.SplitLevi
  declarations:
  - Langlands.HarishChandra.IsSplitLevi
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# The compact and split summands of a minimal Levi algebra

**Definition.** Let $`(\mathfrak m_0,C)`$ be an algebraic pair. A family $`Y_y\in\mathfrak m_0`$ describes its split summand if each $`Y_y`$ is central and fixed by $`C`$, every element of $`\mathfrak m_0`$ is $`Z+Y_y`$ for some $`Z\in\mathfrak c=\mathrm{Lie}\thinspace C`$ and some $`y`$, and there is a linear projection of $`\mathfrak m_0`$ onto $`\mathfrak c`$ killing every $`Y_y`$. The sum is then direct.
