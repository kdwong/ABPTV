---
id: harish_chandra.jacquet_tests
title: Generalized weights and annihilators of restricted functionals
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_spectrum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTests
  declarations:
  - Langlands.HarishChandra.Jacquet.testSpace
  - Langlands.HarishChandra.Jacquet.testSpace_ker
  - Langlands.HarishChandra.Jacquet.testSpace_generalized
  - Langlands.HarishChandra.Jacquet.testSpace_filtration
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generalized weights and annihilators of restricted functionals

**Definition.** For an $`A`$-stable subspace $`U\subset D`$, let
$`\mathcal T_\chi(U)`$ be the space of $`f\in D^*`$ admitting an
annihilator of the restriction to $`U`$ under $`A^t`$ which is nonzero
on $`\chi-\mathbb R_{\ge0}`$.

**Lemma.** The space $`\mathcal T_\chi(U)`$ contains $`U^\perp`$.
For all $`\mu`$ with $`\mathrm{Re}\mu<-\mathrm{Re}\chi`$
and integers $`m\ge0`$,

$$
(-A^t-\mu)^mf\in\mathcal T_\chi(U)\quad\Longrightarrow\quad
 f\in\mathcal T_\chi(U).
$$

**Proof.** Products of annihilators work for sums, since $`A`$ preserves
$`U`$. Use the constant polynomial $`1`$ on $`U^\perp`$. For the second
assertion multiply an annihilator by $`(x+\mu)^m`$. Its additional
root has real part strictly larger than $`\mathrm{Re}\chi`$.
$`\square`$

**Corollary.** Let $`F_0\subset\cdots\subset F_s`$ be a filtration of
linear forms with $`F_0\subset U^\perp`$. Suppose each successive
quotient is spanned by generalized weight vectors for $`-A^t`$
with weights as in the lemma. Then $`F_s\subset\mathcal T_\chi(U)`$.

**Proof.** Apply the lemma successively to lifts of the spanning vectors
and use linearity. $`\square`$
