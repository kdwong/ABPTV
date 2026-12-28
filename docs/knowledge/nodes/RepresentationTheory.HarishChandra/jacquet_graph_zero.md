---
id: harish_chandra.jacquet_graph_zero
title: Injectivity of morphisms on submodules of the dual induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_graph
- harish_chandra.polynomial_graph
- harish_chandra.jacquet_estimate
- harish_chandra.jacquet_projection
- harish_chandra.jacquet_positive
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetGraphZero
  declarations:
  - Langlands.HarishChandra.Jacquet.graph_zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Injectivity of morphisms on submodules of the dual induction

Let $`\pi`$ be a monoid action on $`D`$ by complex linear operators.
Suppose every nonzero submodule of $`D`$ maps onto $`E`$ by a linear
map $`q:D\to E`$. Let $`\mathfrak u`$ be a finite-dimensional nilpotent
Lie algebra acting on $`D`$, and let $`A`$ be an endomorphism of $`D`$.
Assume the actions of $`A`$ and $`\mathfrak u`$ are among the operators
of $`\pi`$. Suppose $`D`$ is finitely generated over $`U(\mathfrak u)`$,
$`qA=\chi q`$, and $`q(\mathfrak uD)\ne E`$. Let $`N`$ be a set of
operators from $`\mathfrak u`$ having positive weights under
$`\mathrm{ad}(A)`$ in a finite set. Assume the
[[node:harish_chandra.jacquet_estimate|ordinary exponent condition]]
for $`A,N,\chi,\ker q`$.

**Theorem.** If $`R\subset D\oplus D`$ is a submodule for the diagonal
action, $`(0,w)\in R`$ implies $`w=0`$, and $`(v,0)\in R`$ for some
$`v\ne0`$, then $`(x,y)\in R`$ implies $`y=0`$. Equivalently every nonzero
morphism from a submodule to $`D`$ is injective.

**Proof.** The first coordinates of pairs $`(v,0)`$ form a nonzero
submodule, hence map onto $`E`$. Given $`(x,y)\in R`$, subtract such
a pair to arrange $`qx=0`$. The
[[node:harish_chandra.jacquet_projection|normalized polynomials]]
associated to the exponent condition send $`\ker q`$ into
$`N^jD\subset\mathfrak u^jD`$. Apply
[[node:harish_chandra.jacquet_graph|the graph lemma]] with
$`Z=q(\mathfrak u D)`$ to conclude $`qy\in Z`$. The second projection
of $`R`$ is a submodule. If nonzero, it would map onto $`E`$,
contradicting $`Z\ne E`$. Finally a subspace $`R`$ with the stated
uniqueness of the second coordinate is the graph of a morphism
on its first projection. $`\square`$
