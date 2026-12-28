---
id: harish_chandra.uniform_intersection
title: A uniform degree for the first coinvariant of a submodule
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graded_layers
- harish_chandra.jacquet_bounds
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.UniformIntersection
  declarations:
  - Langlands.HarishChandra.Jacquet.uniform_intersection
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A uniform degree for the first coinvariant of a submodule

**Lemma.** Let $`A`$ be an endomorphism of $`V`$ normalizing a set
$`N`$ of operators by $`[A,Y]=c_Y Y`$ with $`c_Y`$ in a finite
subset of $`[\epsilon,\infty)`$, $`\epsilon>0`$. Suppose
$`p(A)V\subseteq NV`$ and the roots of $`p`$ have real parts
at least $`b`$. Let $`L\subseteq U\subseteq V`$ be $`A`$-stable
with $`q(A)U\subseteq L`$, the roots of $`q`$ having real parts
at most $`c`$. Suppose $`U\cap N^mV\subseteq L`$ for some $`m`$.
Then $`U\cap N^dV\subseteq L`$ whenever $`b+d\epsilon>c`$.

**Proof.** For each $`j\ge d`$ take the polynomial $`p_j`$ of
the graded layer lemma. Its roots have real parts at least
$`b+j\epsilon>c`$, so $`rq+sp_j=1`$ for some polynomials $`r,s`$.
If $`v\in U\cap N^jV`$, then $`r(A)q(A)v\in L`$ and
$`s(A)p_j(A)v\in U\cap N^{j+1}V`$. Thus containment in $`L`$
at $`j+1`$ gives containment at $`j`$. Descend from $`d+m`$.
$`\square`$
