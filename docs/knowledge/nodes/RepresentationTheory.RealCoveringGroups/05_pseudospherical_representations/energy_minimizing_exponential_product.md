---
id: unitary_shimura.energy_minimizing_exponential_product
title: Existence of a minimizing product of exponentials
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.small_energy_exponential_product
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.EnergyMinimizingExponentialProduct
  declarations:
  - Langlands.RealCoveringGroups.exists_energy_minimizing_exponential_product_of_mem_connectedComponent
verification:
  alignment: pending
---

# Existence of a minimizing product of exponentials

**Proposition.** Let $`G`$ be a finite-dimensional real Lie group
with Lie algebra $`\mathfrak g`$. Fix a norm on $`\mathfrak g`$ and a real
bilinear form $`B`$ satisfying $`B(X,X)>0`$ for every nonzero $`X`$. For each
$`r>0`$ and each $`g`$ in the identity component of $`G`$, there is a finite sequence $`X_1,\ldots,X_m`$ of
norm less than $`r`$ such that $`g=\exp X_1\cdots\exp X_m`$ and

$$
\sum_{i=1}^m B(X_i,X_i)\leq \sum_{i=1}^m B(Y_i,Y_i)
$$

for every sequence $`Y_1,\ldots,Y_m`$ of the same length with
$`\lVert Y_i\rVert\leq r`$ for all $`i`$ and
$`g=\exp Y_1\cdots\exp Y_m`$.

**Proof.** The function $`Q(X)=B(X,X)`$ is continuous and has a positive
lower bound $`\delta`$ on the sphere of radius $`r`$, by compactness and
positivity. If the sphere is empty, take any $`\delta>0`$. By the
[[node:unitary_shimura.small_energy_exponential_product|small-energy product proposition]],
there is a product with logarithms of norm less than $`r`$ whose total
energy is less than $`\delta`$. Fix the length $`m`$ of this product.
The set of tuples in the $`m`$-fold product of the closed ball of
radius $`r`$ for which $`\exp X_1\cdots\exp X_m=g`$ is nonempty and
compact. The function $`\sum_i Q(X_i)`$ attains its minimum on this
set. At a minimum, each $`Q(X_i)`$ is bounded above by the total
energy, which is less than $`\delta`$. Thus $`\lVert X_i\rVert<r`$ for
every $`i`$. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/EnergyMinimizingExponentialProduct.lean#L118) includes supplementary proofs for this entry.
