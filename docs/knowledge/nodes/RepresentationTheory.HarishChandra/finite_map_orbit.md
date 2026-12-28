---
id: harish_chandra.finite_map_orbit
title: Infinitesimal translates of the inclusion of a subspace
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_polynomial_orbit
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteMapOrbit
  declarations:
  - Langlands.HarishChandra.Osborne.finite_map_orbit
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Infinitesimal translates of the inclusion of a subspace

**Corollary.** Let $`V`$ be a module for a finite-dimensional complex Lie algebra $`\mathfrak l`$ and $`M\subseteq V`$ a subspace. Suppose each element of some finite spanning family of $`\mathfrak l`$ satisfies a product of quadratic factors on $`M`$, with one product for each element. Then the inclusion $`M\hookrightarrow V`$ lies in a finite-dimensional subspace of $`\mathrm{Hom}(M,V)`$ stable under postcomposition by $`\mathfrak l`$.

**Proof.** Postcomposition defines a Lie action. The polynomial relations on $`M`$ are precisely the corresponding relations on the inclusion since evaluation at every vector intertwines this action with the original action. Apply the finite-dimensionality proposition to the line spanned by the inclusion. $`\square`$
