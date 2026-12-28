---
id: harish_chandra.weight_filtration
title: Real parts of weights on the nilradical torsion space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_torsion
- harish_chandra.cokernel_exponent
- harish_chandra.jacquet_eigenforms
- harish_chandra.jacquet_estimate
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.WeightFiltration
  declarations:
  - Langlands.HarishChandra.Jacquet.exponents
  - Langlands.HarishChandra.Jacquet.HasWeightFiltration
  - Langlands.HarishChandra.Jacquet.HasWeightFiltration.below
  - Langlands.HarishChandra.Jacquet.HasWeightFiltration.quotient
  - Langlands.HarishChandra.Jacquet.HasWeightFiltration.vanishing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Real parts of weights on the nilradical torsion space

**Definition.** Let $`V`$ be a complex vector space, let $`A\in\mathrm{End}(V)`$ and let $`N`$ be a set of endomorphisms. Denote the [[node:harish_chandra.jacquet_torsion|nilradical torsion space]] by $`D_N(V)`$. Its set of exponents for $`A`$ consists of the numbers $`\eta`$ for which some $`0\ne f\in D_N(V)`$ satisfies $`fA=-\eta f`$.

For $`U\subseteq V`$ a subspace and $`S\subseteq\mathbb R`$, consider a finite increasing $`-A^*`$-stable filtration $`F_0\subseteq\cdots\subseteq F_s=D_N(V)`$ such that $`F_0`$ annihilates $`U`$ and the successive quotients are spanned by generalized weight vectors with real parts in $`S`$.

**Proposition.** Suppose $`S\subset(-\infty,b)`$ with $`b\in\mathbb R`$. Each term after the initial term is contained in the span of vectors generalized of real weight below $`b`$ modulo its predecessor. If $`U=\ker e`$ and $`T,q,e`$ satisfy the assumptions of [[node:harish_chandra.cokernel_exponent|the elimination proposition]], every exponent on the quotient has real part below $`b`$, provided $`q`$ intertwines the actions of the grading and nilradical operators. If $`U=V`$ and $`b=-\mathrm{Re}\chi`$, the ordinary eigenforms of transpose weight $`\chi`$ vanish.

**Proof.** The preceding term is included in the indicated span using exponent zero on the polynomial factor $`( -A^*-\mu)^0`$ for $`\mu=b-1`$. For the other generators the assertion follows from the hypothesis on $`S`$. Pullback by $`q`$ sends torsion functionals to torsion functionals since $`q`$ maps every power of the nilradical into the corresponding power. Apply the elimination proposition. For $`U=V`$ the first term vanishes, so [[node:harish_chandra.jacquet_eigenforms|the eigenform criterion]] applies. $`\square`$
