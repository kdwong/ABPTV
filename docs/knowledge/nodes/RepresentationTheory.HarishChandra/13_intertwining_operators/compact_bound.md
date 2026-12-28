---
id: unitary_shimura.compact_bound
title: Integrable majorants uniform on a compact orbit
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_haar
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.CompactBound
  declarations:
  - Langlands.RealCoveringGroups.compact_orbit_bound
  - Langlands.RealCoveringGroups.compact_pair_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Integrable majorants uniform on a compact orbit

Let $`\rho`$ be a rational representation of a complex affine group $`K`$
on a vector space $`V`$, and let $`u:R\to K`$ be a map from a compact
space such that regular functions pull back to continuous functions.
Let $`(N,\mu)`$ be a measure space.

**Lemma.** Suppose $`T_{t,n}`$ is a family of linear forms on $`V`$, for
$`t\in\mathbb R`$ and $`n\in N`$. Suppose that for each $`x\in V`$ there
is an integrable function $`d_x`$ with
$`|T_{t,n}(x)|\le d_x(n)`$ for all sufficiently large $`t`$, almost
everywhere in $`n`$. For every $`v\in V`$ the same assertion holds for
$`T_{t,n}(\rho(u(k(t,n)))v)`$, where $`k:\mathbb R\times N\to R`$
is arbitrary.

**Proof.** The compact orbit lies in a finite-dimensional rational
submodule with basis $`v_1,\ldots,v_s`$. Extend the coordinate
functionals to $`V`$. The resulting matrix coefficients are regular
and hence bounded on $`R`$, say by $`C_i`$ in the $`i`$th coordinate.
Take $`\sum_i C_i d_{v_i}`$. For each sufficiently large $`t`$ the
finite intersection of the sets of full measure for the basis
vectors has full measure. The triangle inequality gives the claim
on that intersection. $`\square`$

**Corollary.** The analogous statement holds for a family of
bilinear forms and two independently varying compact translates
in two rational representations.

**Proof.** Apply the lemma successively in the second and then
the first variable. $`\square`$
