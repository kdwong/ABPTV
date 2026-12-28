---
id: harish_chandra.powers_morphism
title: Nilradical powers under linear maps
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_power
- harish_chandra.jacquet_estimate
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PowersMorphism
  declarations:
  - Langlands.HarishChandra.Jacquet.map_power_range_le
  - Langlands.HarishChandra.Jacquet.map_power_eq
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nilradical powers under linear maps

**Lemma.** Let $`X_i`$ and $`Y_i`$ be two families of linear operators on $`V`$ and $`W`$ respectively. Let $`V_d`$ and $`W_d`$ be the sums of the images of all words of length $`d`$ in the respective families. If $`f:V\to W`$ satisfies $`fX_i=Y_i f`$, then $`f(V_d)\subseteq W_d`$. Equality holds for every $`d`$ if $`f`$ is surjective.

**Proof.** In degree zero the assertions concern the image of $`f`$. Passing from $`d`$ to $`d+1`$ amounts to applying each operator and taking the sum. The intertwining relation carries inclusions and equalities to the next degree. $`\square`$
