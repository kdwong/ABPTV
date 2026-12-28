---
id: harish_chandra.depth_of_embedding
title: Uniform intersection with higher powers on an embedded module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.uniform_intersection
- harish_chandra.artin_rees
- harish_chandra.lie_generation
- harish_chandra.powers_morphism
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.DepthOfEmbedding
  declarations:
  - Langlands.HarishChandra.Jacquet.depth_of_embedding
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniform intersection with higher powers on an embedded module

**Proposition.** Let $`\mathfrak u`$ be finite-dimensional nilpotent, $`V,W`$ two modules, and $`i:V\to W`$ an injection intertwining both $`\mathfrak u`$ and endomorphisms $`A`$ of $`V`$ and $`B`$ of $`W`$. Suppose that $`W`$ is finitely generated, $`A`$ preserves $`\mathfrak u^j V`$ and a spanning family of the action of $`\mathfrak u`$ on $`W`$ is graded by $`B`$ in a finite set of weights at least $`\epsilon>0`$. Let $`p`$ annihilate $`W/\mathfrak uW`$ with all its roots of real part at least $`b`$. Suppose $`q(A)V\subseteq \mathfrak u^j V`$ with all roots of $`q`$ of real part at most $`c`$. For every integer $`d`$ with $`c<b+d\epsilon`$,

$$
 i^{-1}(\mathfrak u^dW)\subseteq\mathfrak u^j V .
$$

**Proof.** Apply Artin–Rees to the decreasing filtration $`i(\mathfrak u^r V)`$ of the embedded submodule. This gives the inclusion at some unspecified order. Both the submodule and $`i(\mathfrak u^j V)`$ are stable under $`B`$, and $`q(B)`$ maps the former into the latter. The uniform intersection lemma gives the stated order. Injectivity concludes the proof. $`\square`$
