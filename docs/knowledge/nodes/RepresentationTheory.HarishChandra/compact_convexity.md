---
id: harish_chandra.compact_convexity
title: A linear inequality on a compact adjoint orbit
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_critical
- harish_chandra.split_perturbation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactConvexity
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.maximum_of_commuting
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A linear inequality on a compact adjoint orbit

**Theorem.** Use the orthogonal decomposition of
[[node:harish_chandra.cartan_critical]] and take $a,H\in\mathfrak p$
with a finite spanning family of simultaneous adjoint eigenvectors.
Assume $y_k=\operatorname{Ad}(k^{-1})a$ belongs to $\mathfrak p$
on the compact real form, and that the Killing pairings of
$[Z_j,y_k]$ with $H$ and with $a$ are real. Suppose
$\operatorname{Re}\kappa(H,y_k)\le\operatorname{Re}\kappa(H,a)$
whenever $[y_k,a]=0$. Then this inequality holds for all $k$.

**Proof.** Let $C$ be the maximum of
$\operatorname{Re}\kappa(a,y_k)$. By
[[node:harish_chandra.cartan_critical]], a maximum of
$\operatorname{Re}\kappa(H+ta,y_k)$ occurs at a point commuting
with $H+ta$. For all sufficiently small $t>0$, that point commutes
with $a$ by [[node:harish_chandra.split_perturbation]].
For each fixed $k$ this gives
$$
 \operatorname{Re}\kappa(H,y_k)+t\operatorname{Re}\kappa(a,y_k)
 \le\operatorname{Re}\kappa(H,a)+tC.
$$
Let $t$ decrease to zero. $\square$
