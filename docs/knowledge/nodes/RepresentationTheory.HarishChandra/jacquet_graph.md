---
id: harish_chandra.jacquet_graph
title: An extremal weight on the graph of a morphism
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.artin_rees
- harish_chandra.lie_generation
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetGraph
  declarations:
  - Langlands.HarishChandra.Jacquet.graph_weight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An extremal weight on the graph of a morphism

Let $`D`$ be finitely generated under the action of a finite-dimensional
nilpotent Lie algebra $`\mathfrak u`$, $`A`$ a linear endomorphism of
$`D`$, $`q:D\to E`$ a linear map, $`\chi\in\mathbb C`$ and $`Z`$ a subspace
of $`E`$. Assume

$$
 qA=\chi q,\qquad q(\mathfrak uD)\subset Z,\qquad
 b_j(\chi)=1,\qquad b_j(A)\ker q\subset \mathfrak u^j D
$$

for polynomials $`b_j`$ and all $`j\ge0`$.

**Lemma.** Let $`R\subset D\oplus D`$ be a linear subspace stable
under the diagonal actions of $`A`$ and $`\mathfrak u`$ such that
$`(0,y)\in R`$ implies $`y=0`$. If $`(x,y)\in R`$ and $`qx=0`$, then
$`qy\in Z`$.

**Proof.** Write $`W`$ for the first projection of $`R`$ and
$`W'`$ for the first projection of $`R\cap(D\oplus q^{-1}Z)`$.
One has $`\mathfrak u W\subset W'\subset W`$. Apply
[[node:harish_chandra.artin_rees|Artin–Rees]] to the filtration
$`W,W',W',\ldots`$ to find $`j`$ such that
$`W\cap\mathfrak u^j D\subset W'`$. Then
$`(b_j(A)x,b_j(A)y)\in R`$, with $`b_j(A)x\in W'`$. The second
component is uniquely determined by the first. Thus
$`qy=q b_j(A)y\in Z`$. $`\square`$
