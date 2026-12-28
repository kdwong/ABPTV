---
id: harish_chandra.bounded_generators
title: Generators bounded by a prescribed seminorm
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.polynomial_estimate
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.BoundedGenerators
  declarations:
  - Langlands.HarishChandra.Jacquet.bounded_generators
  - Langlands.HarishChandra.Jacquet.bounded_monomials
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generators bounded by a prescribed seminorm

**Lemma.** A complex algebra of finite type has a finite set of generators $`S`$ with $`p(x)\le1`$ for each $`x\in S`$, where $`p`$ is any prescribed seminorm. If $`p`$ is submultiplicative and $`p(1)\le1`$, then $`p(w)\le1`$ on every monomial in these generators.

**Proof.** Replace each generator $`x`$ by $`(1+p(x))^{-1}x`$. The resulting elements generate the same algebra. Apply submultiplicativity repeatedly. $`\square`$
