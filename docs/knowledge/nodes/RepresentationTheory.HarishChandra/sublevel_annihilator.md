---
id: harish_chandra.sublevel_annihilator
title: Uniform polynomial relations on each compact spectral subspace
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.spectral_product
- harish_chandra.integral_squares
- harish_chandra.bounded_frequencies
- harish_chandra.compact_enlargement
- harish_chandra.restricted_laplacian
- harish_chandra.orthogonal_casimir
- harish_chandra.casimir_sublevel
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SublevelAnnihilator
  declarations:
  - Langlands.HarishChandra.Casimir.IsCompactForm.sublevel_annihilator
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniform polynomial relations on each compact spectral subspace

**Proposition.** Let $`(\rho,\sigma)`$ be a $`(\mathfrak g,K)`$-module and $`Y`$ an integral direction in the real span of a compact family $`z_i`$. For every real $`b`$ there is a finite list $`L`$ of real numbers such that $`Q_L(d\rho(Y))`$ kills the entire spectral subspace of compact Casimir eigenvalues at most $`b`$.

**Proof.** Write $`Y=\sum_i t_i z_i`$. Use the list of integral squares bounded by $`(\sum_i|t_i|)^2\max(b,0)`$. The spectral subspace is a sum of eigenspaces, each stable under $`K`$ by orthogonal invariance. A vector of a single eigenspace belongs to a finite-dimensional rational compact submodule there. Pass to its underlying real vector space. The compact Casimir is scalar there. Every nonnegative eigenvalue of the negative square of $`d\rho(Y)`$ has integral square root by the coefficient lemma. The proposition on scalar compact eigenspaces gives annihilation. The inclusion intertwines the endomorphisms and hence their quadratic products. $`\square`$
