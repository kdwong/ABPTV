---
id: harish_chandra.transport_torsion_tests
title: Transport of torsion tests with a fixed evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_torsion
- harish_chandra.powers_morphism
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.TransportTorsionTests
  declarations:
  - Langlands.HarishChandra.Jacquet.transport_torsion_tests
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Transport of torsion tests with a fixed evaluation

**Lemma.** Let $`\alpha:V\to W`$ be a surjective linear map intertwining
two actions of $`\mathfrak u`$ and endomorphisms $`A,B`$ of the respective
spaces. Suppose $`q=r\alpha`$ for linear maps to the same space $`E`$.
If for every $`\mathfrak u`$-torsion functional $`f`$ on $`V`$ some polynomial
$`p`$ without zeros on $`\chi-\mathbb R_{\geq0}`$ satisfies
$`f(p(A)\ker q)=0`$, then the same assertion holds for $`W,B,r`$.

**Proof.** Precompose the given form on $`W`$ with $`\alpha`$. This gives
a torsion functional since $`\alpha`$ maps each power of $`\mathfrak u`$
into the corresponding power. Now $`\alpha(\ker q)=\ker r`$ by
surjectivity, and $`\alpha p(A)=p(B)\alpha`$. $`\square`$
