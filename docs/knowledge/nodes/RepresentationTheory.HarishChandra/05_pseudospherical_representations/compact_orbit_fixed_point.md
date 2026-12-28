---
id: unitary_shimura.compact_orbit_fixed_point
title: A fixed point in the closed convex hull of a compact orbit
kind: lemma
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactOrbitFixedPoint
  declarations:
  - Langlands.RealCoveringGroups.exists_fixed_in_closedConvexHull
verification:
  alignment: pending
---

# A fixed point in the closed convex hull of a compact orbit

**Lemma.** Let $`K`$ be a compact group acting linearly on a
finite-dimensional real vector space $`V`$. Suppose that every orbit
map is continuous. For each $`v\in V`$, the closed convex hull $`C`$ of
$`Kv`$ contains a $`K`$-fixed vector.

**Proof.** Choose a Euclidean norm on $`V`$. Since $`Kv`$ is compact,
its convex hull is bounded. Thus $`C`$ is compact. For each $`k\in K`$,
the linear automorphism $`k`$ preserves $`Kv`$ and hence $`C`$.
The function

$$
r(x)=\max_{k\in K}\Vert kx\Vert
$$

is lower semicontinuous as a supremum of continuous functions.
The maximum exists by compactness of $`K`$. Choose $`x\in C`$ minimizing
$`r`$ on $`C`$. Suppose that $`gx\ne x`$ for some $`g\in K`$. The midpoint
$`y=(gx+x)/2`$ belongs to $`C`$. Choose $`k`$ with $`\Vert ky\Vert=r(y)`$.
The distinct points $`kgx`$ and $`kx`$ have norm at most $`r(x)`$.
Strict convexity of the Euclidean ball gives $`\Vert ky\Vert<r(x)`$,
contrary to minimality. Hence $`gx=x`$ for every $`g\in K`$. $`\square`$
