---
id: harish_chandra.jacquet_lowering
title: The filtration degree of an infinitesimal operator
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetLowering
  declarations:
  - Langlands.HarishChandra.Jacquet.lowering
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The filtration degree of an infinitesimal operator

**Lemma.** Let $`\sigma`$ be a complex Lie algebra representation on $`V`$ with $`\mathfrak g`$ finite-dimensional. Let $`H\in\mathfrak g`$ and let $`R`$ be a set of eigenvectors of $`\mathrm{ad}H`$ with positive real eigenvalues at least $`\epsilon>0`$. Put $`\mathcal N=\sigma(R)`$. For each vector $`X\in\mathfrak g`$ of real weight $`r`$ there exists an integer $`d\ge0`$ such that

$$
\sigma(X)\mathcal N^{n+d}V\subset\mathcal N^n V
$$

for every $`n\ge0`$.

**Proof.** Choose an upper bound $`b`$ for real eigenvalues of $`\mathrm{ad}H`$. We prove the assertion for every $`d`$ with $`r+d\epsilon>b`$. For $`d=0`$, $`X=0`$. For $`d+1`$, induct on $`n`$ starting at zero. For $`Y\in R`$ and $`w\in\mathcal N^{n+d+1}V`$ write

$$
\sigma(X)\sigma(Y)w=\sigma(Y)\sigma(X)w+\sigma([X,Y])w.
$$

By induction on $`n`$, $`\sigma(X)w`$ belongs to $`\mathcal N^n V`$. The bracket has weight $`r+c`$ for $`c\ge\epsilon`$. Thus $`r+c+d\epsilon>b`$ and induction on $`d`$ places the second term in $`\mathcal N^{n+1}V`$ as well. $`\square`$
