---
id: harish_chandra.product_action
title: The action on an unrestricted product of Lie modules
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_degree
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.ProductAction
  declarations:
  - Langlands.HarishChandra.Osborne.productAction
  - Langlands.HarishChandra.Osborne.productAction_apply
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# The action on an unrestricted product of Lie modules

**Definition.** If $`\sigma_j`$ is a Lie algebra representation on $`V_j`$ for each $`j\in J`$, the product representation $`\sigma`$ on $`\prod_{j\in J}V_j`$ is defined by $`(\sigma(X)v)_j=\sigma_j(X)v_j`$. The Lie identity holds in each coordinate.
