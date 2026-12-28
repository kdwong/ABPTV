---
id: harish_chandra.line_pullback
title: Pullback of specializations from one relative root direction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_along
- harish_chandra.line_value
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.LinePullback
  declarations:
  - Langlands.HarishChandra.polynomial_pullback
  - Langlands.HarishChandra.IsLineSpecialization.pullback
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Pullback of specializations from one relative root direction

Let $`l`$ be a complex linear form on the parameter space
$`\Omega`$ with $`l(a)=1`$. Polynomial functions of one variable
pull back to polynomials by $`l`$. A regular specialization of
an intertwining family at $`l(x)`$ off a countable exceptional
set yields a regular specialization at $`x`$ on a subset of
$`\Omega`$ generic along $`a`$.

**Proof.** Pull back the generators of the polynomial algebra,
then pull back the identities defining each regular coefficient.
The map $`t\mapsto l(y+ta)=l(y)+t`$ is injective for all $`y`$, so
the preimage of the exceptional set on each such line is
countable. $`\square`$
