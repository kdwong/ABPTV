---
id: harish_chandra.compact_slope
title: An affine weight on a compact direction is constant
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_differentiation
- harish_chandra.finite_quotient_spectrum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompactSlope
  declarations:
  - Langlands.HarishChandra.Jacquet.compact_slope
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An affine weight on a compact direction is constant

**Lemma.** Let $`V`$ be countably spanned and let $`\sigma_z`$ be a family of infinitesimal actions compatible with the same rational compact representation. Fix a compact Lie algebra element $`X`$. Suppose that for uncountably many $`z`$ there is a nonzero eigenform for $`\sigma_z(X)`$ of weight $`c+z b`$. Then $`b=0`$.

**Proof.** For a fixed vector choose a finite-dimensional compact submodule containing it. The operator on this submodule is independent of $`z`$. The eigenvalue must be a root of its characteristic polynomial whenever the form is nonzero on the given vector. If $`b\ne0`$, only finitely many parameters are possible for each vector of a countable spanning family. This contradicts uncountability. $`\square`$
