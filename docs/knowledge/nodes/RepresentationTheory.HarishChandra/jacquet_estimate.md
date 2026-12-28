---
id: harish_chandra.jacquet_estimate
title: Transport of the exponent estimate on coinvariants
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_power
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEstimate
  declarations:
  - Langlands.HarishChandra.Jacquet.ExcludesRay
  - Langlands.HarishChandra.Jacquet.map_power
  - Langlands.HarishChandra.Jacquet.ExcludesRay.map
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Transport of the exponent estimate on coinvariants

**Definition.** For an operator $`A`$ on $`D`$, generators $`N`$, a subspace
$`U\subset D`$ and $`\chi\in\mathbb C`$ the condition of exclusion of the
ray $`\chi-\mathbb R_{\ge0}`$ means

$$
\exists b\in\mathbb C[x],\quad b(A)U\subset ND,\quad
b(\chi-t)\ne0\quad\text{for all }t\in\mathbb R_{\ge0}.
$$

**Lemma.** Let $`T:D\to D'`$ intertwine two actions $`\sigma,\sigma'`$ of
$`\mathfrak g`$. Let $`R\subset\mathfrak g`$ and $`a\in\mathfrak g`$.
For each $`n`$, $`T`$ carries $`\sigma(R)^nD`$ into $`\sigma'(R)^nD'`$.
Consequently the stated condition for $`\sigma(a),\sigma(R),U`$
implies it for $`\sigma'(a),\sigma'(R),U'`$ whenever $`U'\subset T(U)`$.

**Proof.** Induct on the number of factors and use
$`T\sigma(Y)=\sigma'(Y)T`$ for $`Y\in R`$. Since
$`Tb(\sigma(a))=b(\sigma'(a))T`$, one can use the same polynomial.
$`\square`$
