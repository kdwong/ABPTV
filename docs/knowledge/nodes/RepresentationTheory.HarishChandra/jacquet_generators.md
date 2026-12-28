---
id: harish_chandra.jacquet_generators
title: The Levi action on the nilradical filtration
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_power
- harish_chandra.jacquet_action
- harish_chandra.jacquet_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetGenerators
  declarations:
  - Langlands.HarishChandra.Jacquet.group_stable
  - Langlands.HarishChandra.Jacquet.lie_stable
  - Langlands.HarishChandra.Jacquet.project_surjective
  - Langlands.HarishChandra.Jacquet.weight_finite
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Levi action on the nilradical filtration

**Lemma.** Let $`R\subset\mathfrak g`$, let $`\sigma`$ be a representation on $`D`$,
and put $`N=\sigma(R)`$. An endomorphism $`T`$ satisfying
$`T\sigma(Y)=\sigma(Y')T`$ for some $`Y'\in R`$ for every $`Y\in R`$ preserves
$`N^nD`$ for every $`n`$. The same conclusion holds for $`\sigma(X)`$ if
$`[X,R]\subset R`$.

**Proof.** In the first case commute $`T`$ through each product of $`n`$
generators. In the second case expand the commutator with the product.
Each term still contains $`n`$ factors. $`\square`$

**Proposition.** Suppose $`q:D\to W`$ kills $`ND`$, $`qA=\chi q`$, and the
annihilating polynomials of [[node:harish_chandra.jacquet_projection|the lifting theorem]]
are given. The projection from $`D`$ onto the weight space $`Z`$ of weight
$`\chi`$ in the completion is surjective. If a group $`H`$ acts locally
finitely on $`D`$, commutes with $`A`$ and preserves every $`N^nD`$, the
translates in the completion of each $`z\in Z`$ lie in a finite-dimensional
subspace.

**Proof.** Represent the first component of $`z`$ by $`f\in D`$.
The value $`qf`$ is independent of the representative. The uniqueness
part of the lifting theorem gives $`z=\mathrm{pr}(f)`$. The translates
are in the image under $`\mathrm{pr}`$ of any finite-dimensional
$`H`$-stable subspace containing $`f`$, by equivariance of the projection.
$`\square`$
