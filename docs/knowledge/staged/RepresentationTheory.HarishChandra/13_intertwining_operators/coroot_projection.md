---
id: unitary_shimura.coroot_projection
title: Projection of positive complex coroots to the split Cartan
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_variables
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CorootProjection
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.IsCorootProjection
---

# Projection of positive complex coroots to the split Cartan

**Definition.** Let $`B`$ be a base of a complex root system on $`\mathfrak h^*`$ and $`b`$ a base of a restricted root system. Write $`Z`$ for the split Cartan coordinates and $`U\subset\mathfrak h`$ for the compact directions. The bases have *compatible coroot projections* if $`y\mapsto Z(y,0)`$ is additive and, for every simple complex root $`\alpha`$, there are $`c_{\alpha i}\ge0`$ such that

$$
 \alpha^\vee-\sum_{i\in b} c_{\alpha i} Z(\alpha_i^\vee,0)\in U .
$$

Here the coroot $`\alpha_i^\vee`$ is viewed as a linear form on the restricted weight space.
