---
id: harish_chandra.ordinary_type
title: Ordinary weights and a common compact quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.ordinary_weight
- harish_chandra.persistent_type
- harish_chandra.levi_coinvariants
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryType
  declarations:
  - Langlands.HarishChandra.Jacquet.ordinary_type
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary weights and a common compact quotient

Let $`(\rho,\sigma_z)`$ be a family of algebraic $`(\mathfrak g,K)`$-modules on a countably spanned space $`V`$. Let $`C\subset K`$ be a reductive subgroup normalizing $`\mathfrak u`$ and fixing $`Z_y`$ for every $`y`$. Let $`\mu_z`$ be an ordinary weight for $`Z_y`$ on $`V/\mathfrak u V`$ for uncountably many parameters.

**Theorem.** There exists an irreducible finite-dimensional rational $`C`$-module $`T`$ such that for uncountably many $`z`$ there is a nonzero $`C`$-map $`p_z:V\to T`$ satisfying

$$
 p_z\sigma_z(\mathfrak u)=0,\qquad
 p_z\sigma_z(Z_y)=\mu_z(y)p_z.
$$

**Proof.** Choose a nonzero ordinary form $`f_z`$ at each parameter under consideration. The intersection of the kernels of $`f_z\rho(k)`$ over $`k\in C`$ is a proper $`C`$-submodule. It contains $`\mathfrak uV`$ and all $`(\sigma_z(Z_y)-\mu_z(y))V`$ by the normalization and fixed point assumptions. Apply the theorem on a common simple quotient. $`\square`$
