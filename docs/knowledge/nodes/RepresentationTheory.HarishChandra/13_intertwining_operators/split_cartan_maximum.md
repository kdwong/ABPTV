---
id: unitary_shimura.split_cartan_maximum
title: The compact bound in dominant split directions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan
- unitary_shimura.weyl_maximum
- harish_chandra.split_normalizer
- harish_chandra.real_orbit
- harish_chandra.compact_convexity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartanMaximum
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.maximum
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The compact bound in dominant split directions

**Theorem.** Given split Cartan coordinates, let $x(\alpha_j)>0$ for
every simple root. For all $i$ and $k\in L$,
$$
\operatorname{Re}\kappa(D_i,\operatorname{Ad}(k^{-1})A(x))
\leq\operatorname{Re}\kappa(D_i,A(x)).
$$

**Proof.** Reality on the compact orbit implies reality of every
compact tangent derivative. By the compact maximum lemma for
commuting translates applied to the common spanning family it suffices
to consider $k$ for which $y=\operatorname{Ad}(k^{-1})A(x)$ commutes
with $A(x)$. The normalizer lemma implies that $\operatorname{Ad}(k)$
preserves the split subspace. The left hand side is therefore
$x(w\omega_i)$ for some $w$. Weyl dominance bounds it by
$x(\omega_i)$, as required. $\square$
