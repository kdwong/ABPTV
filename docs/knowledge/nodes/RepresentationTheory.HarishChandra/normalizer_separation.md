---
id: harish_chandra.normalizer_separation
title: The first coinvariant quotient separates by compact translates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_restriction
- harish_chandra.jacquet_generators
- harish_chandra.iwasawa_grading
- harish_chandra.finite_coinvariants
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.NormalizerSeparation
  declarations:
  - Langlands.HarishChandra.Osborne.normalizer_stable
  - Langlands.HarishChandra.Osborne.IsIwasawa.first_separation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The first coinvariant quotient separates by compact translates

**Lemma.** For a homomorphism $`i:\mathfrak u\to\mathfrak g`$ put $`\mathfrak p_0=N_{\mathfrak g}(i(\mathfrak u))`$, the Lie normalizer. Then $`\mathfrak u V`$ is $`\mathfrak p_0`$-stable in every Lie module $`V`$.

**Proof.** For $`Z\in\mathfrak p_0`$, $`Y\in i(\mathfrak u)`$ one has $`Z(Yv)=[Z,Y]v+Y(Zv)\in \mathfrak uV`$. $`\square`$

**Proposition.** Let $`V`$ be an irreducible admissible algebraic pair module for a reductive Lie algebra, with integral Iwasawa grading for $`i`$. Assume that the split space in that decomposition normalizes $`i(\mathfrak u)`$. Then $`V/\mathfrak uV`$ is finite dimensional and the compact translates of the quotient map separate points of $`V`$.

**Proof.** Irreducibility gives finite generation from the compact span of any nonzero vector. Osborne's lemma gives finite generation over $`U(\mathfrak u)`$, and the polynomial translation theorem gives nonzero first coinvariants. The common kernel of all joint translates of the quotient map is a proper pair submodule and is therefore zero. Since $`\mathfrak g=\mathfrak p_0+\mathfrak k`$ and the kernel is $`\mathfrak p_0`$-stable, the compact separation lemma applies. $`\square`$
