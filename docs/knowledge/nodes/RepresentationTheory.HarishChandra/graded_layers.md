---
id: harish_chandra.graded_layers
title: Growth of the weights on successive nilradical quotients
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_bounds
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.GradedLayers
  declarations:
  - Langlands.HarishChandra.Jacquet.layer_polynomial
  - Langlands.HarishChandra.Jacquet.coprime_layers
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Growth of the weights on successive nilradical quotients

**Lemma.** Let $`A`$ preserve the powers of a set of operators $`N`$ acting on $`V`$, with $`[A,Y]=c_Y Y`$ for $`Y\in N`$, where the numbers $`c_Y`$ belong to a finite set $`S\subset[\epsilon,\infty)`$ with $`\epsilon>0`$. Suppose $`p(A)V\subset NV`$ for some nonzero polynomial $`p`$. If every root of $`p`$ has real part at least $`b`$, then $`N^jV/N^{j+1}V`$ is annihilated by a polynomial all of whose roots have real part at least $`b+j\epsilon`$. For each nonzero polynomial $`d`$, these annihilators can therefore be chosen coprime to $`d`$ for all sufficiently large $`j`$.

**Proof.** Set $`p_0=p`$ and $`p_{j+1}(X)=\prod_{c\in S}p_j(X-c)`$. The factor with $`c=c_Y`$ satisfies $`p_j(A-c)Y=Yp_j(A)`$ and the remaining factors preserve all powers. Each root is translated by at least $`\epsilon`$ in the real direction. Choose $`j`$ large enough that the lower bound exceeds the real parts of all roots of $`d`$. Coprimality follows over the algebraically closed field $`\mathbb C`$. $`\square`$
