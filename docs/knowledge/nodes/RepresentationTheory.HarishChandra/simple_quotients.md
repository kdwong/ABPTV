---
id: harish_chandra.simple_quotients
title: Simple quotients determined by a multiplicity space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.SimpleQuotients
  declarations:
  - Langlands.HarishChandra.equiv_of_multiplicity
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Simple quotients determined by a multiplicity space

**Theorem.** Let a group $`K`$ and a complex Lie algebra $`\mathfrak g`$ act linearly
on $`V,S,T`$. Suppose $`V`$ is semisimple over $`K`$, and $`S,T`$ are nonzero and
simple for the two actions jointly. Let $`p:V\to S`$ and $`q:V\to T`$ be surjective
joint intertwiners. Let $`U`$ be a $`K`$-module and $`i\in\mathrm{Hom}_K(U,V)`$
satisfy $`pi\ne0`$ and $`qi\ne0`$. Suppose that for every
$`f\in\mathrm{Hom}_K(U,V)`$ there exists $`a\in\mathbb C`$ satisfying

$$
 pf=a\thinspace pi,\qquad qf=a\thinspace qi.
$$

Then $`S`$ and $`T`$ are jointly isomorphic.

**Proof.** The subspace $`q(\ker p)\subset T`$ is stable under both actions.
If it is nonzero, simplicity gives $`q(\ker p)=T`$. Given $`(s,t)\in S\oplus T`$,
choose $`x`$ with $`p(x)=s`$ and $`y\in\ker p`$ with $`q(y)=t-q(x)`$. Thus
$`(p,q)`$ maps $`x+y`$ to $`(s,t)`$. By semisimplicity over $`K`$, the map
$`(pi,0):U\to S\oplus T`$ lifts to a $`K`$-intertwiner $`f:U\to V`$. Then
$`0=qf=a\thinspace qi`$ forces $`a=0`$, contradicting $`pf=pi\ne0`$. Hence
$`\ker p\subseteq\ker q`$. Interchanging $`p`$ and $`q`$ gives equality. The map
$`p(v)\mapsto q(v)`$ is consequently a well-defined linear isomorphism, and it
intertwines both actions because $`p`$ and $`q`$ do. $`\square`$
