---
id: harish_chandra.derived_centre
title: Scalar action of the centre of the derived enveloping algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.simple_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.DerivedCentre
  declarations:
  - Langlands.HarishChandra.enveloping_conjugation
  - Langlands.HarishChandra.derived_centre
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Scalar action of the centre of the derived enveloping algebra

**Lemma.** Let $`j:\mathfrak s\to\mathfrak g`$ be a homomorphism such that every $`X\in\mathfrak g`$ acts on $`j\mathfrak s`$ by the same bracket as some $`jY`$. Suppose each compact adjoint action on $`j\mathfrak s`$ lifts to an endomorphism of $`\mathfrak s`$ fixing $`Z(U(\mathfrak s))`$ pointwise. In every irreducible admissible algebraic $`(\mathfrak g,K)`$-module, $`Z(U(\mathfrak s))`$ acts by scalars.

**Proof.** If $`T`$ satisfies $`T\sigma(jY)=\sigma(jaY)T`$ for a Lie endomorphism $`a`$, the corresponding identity for $`U(a)`$ follows by multiplication and linearity. Apply this to the compact operators and to $`\sigma(X-jY)`$ with $`[X-jY,j\mathfrak s]=0`$. The central operators thus commute with $`K`$ and $`\mathfrak g`$. Apply Schur's lemma. $`\square`$
