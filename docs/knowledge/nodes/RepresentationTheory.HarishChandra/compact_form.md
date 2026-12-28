---
id: harish_chandra.compact_form
title: Compact real directions and adapted Lie brackets
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_differential
- harish_chandra.least_eigenvalue
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactForm
  declarations:
  - Langlands.HarishChandra.Casimir.IsCompactForm
  - Langlands.HarishChandra.Casimir.IsAdapted
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Compact real directions and adapted Lie brackets

**Definition.** Let $`(\mathfrak g,K)`$ be a Harish-Chandra pair. For finitely many $`z_i\in\mathrm{Lie}K`$ with images $`Z_i\in\mathfrak g`$, the *compact form conditions* are as follows.

1. For every $`k\in K`$ there exists a complex matrix $`U`$ with $`\sum_i U_{ij}U_{il}=\delta_{jl}`$ and $`\mathrm{Ad}(k)Z_i=\sum_j U_{ij} Z_j`$.
2. On the real dual of every finite-dimensional rational $`K`$-module in the specified universe there is a positive definite real inner product making each transpose $`d\rho(z_i)^t`$ skew symmetric.

**Definition.** Additional directions $`X_j\in\mathfrak g`$ are *adapted* with real constants $`d_{ijk},a_{ijk}`$ and index $`h`$ when

$$
 [Z_i,Z_j]=\sum_k d_{ijk}Z_k,\qquad
 [Z_i,X_j]=\sum_k a_{ijk}X_k,\qquad a_{ijk}=-a_{ikj},
$$

and $`a_{ihk}=0`$ for $`k\ne i`$, while for each $`i`$ either $`2a_{ihi}\ge1`$ or $`a_{ihi}=0`$ with $`z_i=0`$ or $`X_i=0`$ in the latter case. The positive split direction is $`X_h`$. The condition on $`X_i-Z_i`$ imposed in the application to a parabolic is separate.
