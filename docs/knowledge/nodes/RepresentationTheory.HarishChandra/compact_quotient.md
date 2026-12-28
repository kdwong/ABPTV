---
id: harish_chandra.compact_quotient
title: The initial exponent on a quotient of compact sections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cokernel_induction
- harish_chandra.compact_frobenius
- harish_chandra.weight_filtration
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.CompactQuotient
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.compact_range
  - Langlands.HarishChandra.Parabolic.Splitting.compact_exponent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The initial exponent on a quotient of compact sections

Realize normalized induction of an irreducible module $`E`$ on a
pair module $`Y`$ by compact restriction, with evaluation $`e:Y\to E`$.
Let $`F:X\to Y`$ be a nonzero morphism.

**Proposition.** The composite $`eF`$ is surjective. Suppose that a
surjection $`q:Y\to Z`$ kills $`F(X)`$. Let $`a`$ belong to the inducing
parabolic algebra. Assume the nilradical torsion dual of $`Y`$
has a weight filtration for $`a`$ starting with forms vanishing on
$`\ker e`$, with all subsequent real parts strictly less than $`b`$.
Then every exponent of this torsion dual on $`Z`$ has real part
strictly less than $`b`$.

**Proof.** The comparison with algebraic induction preserves
evaluation and carries $`F`$ to a nonzero map. Apply surjectivity
of evaluation on its range. The kernel of evaluation is stable
under $`a`$. The quotient estimate for the weight filtration
applies since $`Y=\ker e+F(X)`$. $`\square`$
