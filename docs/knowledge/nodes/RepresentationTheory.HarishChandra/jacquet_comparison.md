---
id: harish_chandra.jacquet_comparison
title: The morphism space between opposite standard inductions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_induction
- harish_chandra.comparison_induction
- harish_chandra.dual_simplicity
- harish_chandra.dual_admissible
- harish_chandra.intertwiner_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetComparison
  declarations:
  - Langlands.HarishChandra.equal_range_of_scalar
  - Langlands.HarishChandra.Parabolic.jacquet_comparison
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The morphism space between opposite standard inductions

**Theorem.** Let $`P,\bar P`$ be opposite splittings with common Levi,
$`E`$ an irreducible admissible Levi module, and $`\nu`$ an invariant
twist trivial on the compact Lie algebra. Assume the hypotheses on
the Lie algebras in [[node:harish_chandra.jacquet_induction|the Jacquet
image theorem]]. Suppose the ordinary exponent condition and the
restricted Casselman pairing hold for the two standard data
$`(P,E,\nu,a)`$ and $`(\bar P,E^\vee,-\nu,-a)`$, where $`a`$ grades the
first nilradical positively.

Then there is a morphism $`T:I_P(E,\nu)\to I_{\bar P}(E,\nu)`$ with
greatest proper kernel and least nonzero image. Every morphism between these two modules in
the indicated direction is uniquely a scalar multiple of $`T`$.
Every nonzero such morphism has the same kernel, the same image and
that image is irreducible.

**Proof.** The finite dual is irreducible and admissible. If $`a`$
acts on $`E`$ by $`\omega`$, then $`-a`$ acts on $`E^\vee`$ by $`\omega`$.
Apply the Jacquet image theorem twice and
[[node:harish_chandra.comparison_induction|the comparison theorem]].
A nonzero scalar multiple has unchanged kernel and image. The
assertion follows. $`\square`$
