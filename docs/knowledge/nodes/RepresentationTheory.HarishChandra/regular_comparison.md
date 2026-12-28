---
id: harish_chandra.regular_comparison
title: Comparison of opposite ordinary exponents at a regular grading
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.opposite_joint
- harish_chandra.iwasawa_frame
- harish_chandra.compact_lower_ray
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RegularComparison
  declarations:
  - Langlands.HarishChandra.Jacquet.OppositeFrame.compare
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Comparison of opposite ordinary exponents at a regular grading

**Theorem.** Assume the geometric data for a regular grading $`a`$ of a minimal radical $`\mathfrak n`$ and its opposite $`\overline{\mathfrak n}`$. For any algebraic $`(\mathfrak g,K)`$-module $`V`$ with finite-dimensional $`V/\mathfrak nV`$ and with $`V^\vee`$ finitely generated over $`U(\overline{\mathfrak n})`$, each ordinary exponent $`\chi`$ for $`a`$ on $`V/\mathfrak nV`$ yields an ordinary exponent $`\chi-t`$ for $`-a`$ on $`V^\vee/\overline{\mathfrak n}V^\vee`$, for some $`t\ge0`$.

**Proof.** Take a simultaneous ordinary form with $`a`$-exponent $`\chi`$. The extremal coefficient and the Iwasawa formula give a regular frame with a weight equal to one at the identity. Apply the lower ray theorem for the compact realization. $`\square`$
