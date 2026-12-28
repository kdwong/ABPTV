---
id: harish_chandra.jacquet_levi
title: Algebraicity on Levi coinvariants
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_hom
- harish_chandra.jacquet_estimate
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetLevi
  declarations:
  - Langlands.HarishChandra.Jacquet.coinvariant_polynomial
  - Langlands.HarishChandra.Jacquet.levi_polynomial
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraicity on Levi coinvariants

**Lemma.** Let $`A`$ act on $`D`$ preserving $`ND`$. Suppose
$`q:D\to W`$ has kernel $`ND`$ and satisfies $`qA=Bq`$, where $`B`$ is
an endomorphism of a Harish-Chandra module $`W`$. Then there is a
nonzero $`b\in\mathbb C[x]`$ with $`b(A)D\subset ND`$.

**Proof.** Choose a nonzero annihilator of $`B`$ by
[[node:harish_chandra.finite_hom|finiteness of the endomorphism space]].
Then $`qb(A)=b(B)q=0`$. $`\square`$

**Corollary.** Suppose that the natural Levi pair action on the
algebraic quotient $`D/ND`$ makes it a Harish-Chandra module and that
$`A`$ induces the action of a central Levi element fixed by the compact
Levi group. Then the polynomial hypothesis in the eigenvector
criterion holds for every $`A`$-stable subspace of $`D`$.

**Proof.** Apply the lemma to the quotient projection and the action
of the given central element. $`\square`$
