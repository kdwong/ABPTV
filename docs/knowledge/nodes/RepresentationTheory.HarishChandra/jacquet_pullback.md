---
id: harish_chandra.jacquet_pullback
title: Pullback of eigenforms through a quotient sequence
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_eigenforms
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPullback
  declarations:
  - Langlands.HarishChandra.Jacquet.pullback_mem
  - Langlands.HarishChandra.Jacquet.pullback_injective
  - Langlands.HarishChandra.Jacquet.pullback_comp
  - Langlands.HarishChandra.Jacquet.ne_zero_of_pullback
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Pullback of eigenforms through a quotient sequence

**Proposition.** Let $`T:V\to W`$ and $`q:W\to Z`$ intertwine complex representations of a monoid $`\Gamma`$. Fix $`N\subseteq\Gamma`$, $`a\in\Gamma`$ and $`\chi\in\mathbb C`$. Pullback by $`T`$ maps $`D_{\chi,N}(W)`$ to $`D_{\chi,N}(V)`$. If $`q`$ is surjective, $`\ker q\subseteq\mathrm{im}T`$ and $`D_{\chi,N}(Z)=0`$, this pullback is injective. Injectivity on the indicated spaces is preserved by composition. It implies $`T\ne0`$ whenever $`D_{\chi,N}(W)\ne0`$.

**Proof.** The two equations defining an [[node:harish_chandra.jacquet_eigenforms|eigenform]] are preserved by pullback. If two eigenforms agree on $`\mathrm{im}T`$, their difference vanishes on $`\ker q`$ and therefore factors through $`q`$. Surjectivity implies that the induced form on $`Z`$ satisfies the same equations, hence vanishes. Functoriality of pullback gives the assertion on compositions. The zero map induces the zero pullback. $`\square`$
