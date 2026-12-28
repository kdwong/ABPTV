---
id: harish_chandra.polynomial_graph
title: Annihilators of finite order and injectivity on submodules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_graph
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PolynomialGraph
  declarations:
  - Langlands.HarishChandra.Jacquet.graph_zero_of_polynomials
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Annihilators of finite order and injectivity on submodules

**Lemma.** Let $`D`$ be a representation of a monoid, finitely generated over the enveloping algebra of a finite-dimensional nilpotent Lie algebra $`\mathfrak u`$ acting by elements of the represented monoid. Let $`A`$ also belong to this image. Suppose $`q:D\to E`$ is linear, maps every nonzero subrepresentation onto $`E`$, satisfies $`qA=\chi q`$ and $`q(\mathfrak uD)\ne E`$. For each $`j`$ suppose there is a polynomial $`b_j`$ with $`b_j(\chi)=1`$ and $`b_j(A)\ker q\subseteq\mathfrak u^jD`$. Then every invariant graph $`R\subset D\times D`$ containing a pair $`(v,0)`$ with $`v\ne 0`$ has zero second projection. Here a graph means a linear subspace in which the first coordinate determines the second.

**Proof.** The kernel of the graph, viewed in the first factor, maps onto $`E`$. By subtracting a vector of this kernel we may take $`qx=0`$ for any first coordinate $`x`$. The Artin–Rees graph lemma applied to $`Z=q(\mathfrak uD)`$ gives $`qy\in Z`$ for the second coordinate $`y`$. The second projection would evaluate onto $`E`$ if it were nonzero. $`\square`$
