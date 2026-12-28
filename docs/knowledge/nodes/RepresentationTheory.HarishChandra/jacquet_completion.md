---
id: harish_chandra.jacquet_completion
title: Completion with respect to the nilradical
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetCompletion
  declarations:
  - Langlands.HarishChandra.Jacquet.completion
  - Langlands.HarishChandra.Jacquet.component
  - Langlands.HarishChandra.Jacquet.ext
  - Langlands.HarishChandra.Jacquet.compatible
  - Langlands.HarishChandra.Jacquet.of_maps
  - Langlands.HarishChandra.Jacquet.component_of_maps
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Completion with respect to the nilradical

**Definition.** Let $`\mathcal N`$ be endomorphisms of a complex vector space $`V`$ and write $`V_n=V/\mathcal N^n V`$. Define $`\widehat V`$ to be the subspace of $`\prod_{n\ge0}V_n`$ consisting of the families $`x=(x_n)`$ satisfying $`p_{mn}x_n=x_m`$ whenever $`m\le n`$, where $`p_{mn}:V_n\to V_m`$ is the quotient map. Denote the components by $`\mathrm{pr}_n`$.

**Lemma.** A family of linear maps $`a_n:W\to V_n`$ compatible under the $`p_{mn}`$ determines a unique linear map $`W\to\widehat V`$ with components $`a_n`$.

**Proof.** The map $`w\mapsto(a_n(w))_n`$ has image in the subspace by compatibility. Equality of all components gives uniqueness. $`\square`$
