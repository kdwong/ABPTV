---
id: harish_chandra.polynomial_estimate
title: A bound on a polynomial from bounds on monomials
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.resolvent_bound
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.PolynomialEstimate
  declarations:
  - Langlands.HarishChandra.Jacquet.PolynomialEstimate
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A bound on a polynomial from bounds on monomials

**Definition.** For a set $`S`$ in a complex algebra, $`f`$ satisfies the polynomial estimate with degree $`d`$ and constant $`C`$ if, for every seminorm $`q`$ on the algebra and every $`t\ge0`$ bounding $`q`$ on products of at most $`d`$ elements of $`S`$, one has $`q(f)\le Ct`$. The empty product is included.
