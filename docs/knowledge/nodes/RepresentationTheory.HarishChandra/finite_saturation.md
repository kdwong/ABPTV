---
id: harish_chandra.finite_saturation
title: Invariant subspaces and central compact projections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dual_separation
- harish_chandra.finite_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteSaturation
  declarations:
  - Langlands.HarishChandra.central_preserves
  - Langlands.HarishChandra.saturate_projection
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Invariant subspaces and central compact projections

Let $`U\subset V`$ be a compact submodule and $`p:V\to U`$ an
equivariant projection whose composite with the inclusion $`j`$ is
central in $`\mathrm{End}_K(V)`$. Assume $`V`$ is semisimple over $`K`$.

**Lemma.** For any compact submodule $`B`$, $`jp(B)\subset B`$.
If $`B`$ is invariant under the operators $`D_m`$, the maps
$`pD_mj`$ span $`\mathrm{End}(U)`$, and $`0\ne B\cap U`$,
then $`U\subset B`$.

**Proof.** A compact projection onto $`B`$ commutes with $`jp`$.
Thus every $`pD_mj`$ preserves $`B\cap U`$ and so does its linear
span. For $`0\ne u\in B\cap U`$, choose $`f`$ on $`U`$ with $`f(u)=1`$.
The endomorphisms $`w\mapsto f(w)y`$, for $`y\in U`$, carry $`u`$ onto
all of $`U`$. $`\square`$
