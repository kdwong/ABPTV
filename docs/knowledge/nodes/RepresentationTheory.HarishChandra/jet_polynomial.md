---
id: harish_chandra.jet_polynomial
title: Ordinary exponents on finite Taylor quotients
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.powers_morphism
- harish_chandra.top_coefficient
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetPolynomial
  declarations:
  - Langlands.HarishChandra.Jacquet.jet_polynomial
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary exponents on finite Taylor quotients

**Lemma.** Let $`\mathfrak u`$ act on $`W`$ and $`V`$, let $`T`$ be an equivariant endomorphism of $`W`$ and let $`e:W\to V`$ be an equivariant surjection with kernel $`TW`$. Suppose $`B`$ commutes with $`T`$, preserves $`\mathfrak u W`$ and descends to $`A`$ on $`V`$. If $`q(A)V\subseteq\mathfrak uV`$ and $`p:W\to J`$ is an equivariant surjection killing $`T^mW`$ and intertwining $`B`$ with $`D`$, then $`q(D)^mJ\subseteq\mathfrak u J`$.

**Proof.** Since $`e(\mathfrak uW)=\mathfrak uV`$, one has $`q(B)W\subseteq\mathfrak uW+TW`$. Stability and commutation give $`q(B)^rW\subseteq\mathfrak uW+T^rW`$ by induction on $`r`$. Take $`r=m`$ and pass to the quotient. $`\square`$
