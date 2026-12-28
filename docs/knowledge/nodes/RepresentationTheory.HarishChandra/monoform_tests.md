---
id: harish_chandra.monoform_tests
title: Monoformness from the minimal torsion dual
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_coinvariants
- harish_chandra.truncated_tests
- harish_chandra.polynomial_graph
- harish_chandra.monoform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.MonoformTests
  declarations:
  - Langlands.HarishChandra.Jacquet.monoform_of_tests
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Monoformness from the minimal torsion dual

**Theorem.** Let $`D`$ be a representation of a monoid, finitely generated over the enveloping algebra of a finite-dimensional nilpotent Lie algebra $`\mathfrak u`$ acting by elements of the represented monoid. Suppose $`A`$ belongs to the same image, $`q:D\to E`$ evaluates each nonzero subrepresentation onto $`E`$, $`qA=\chi q`$ and $`q(\mathfrak uD)\ne E`$. Suppose $`D\ne 0`$. If for every form $`f`$ killed by some power of $`\mathfrak u`$ there is a polynomial $`p_f`$ nonzero on $`\chi-\mathbb R_{\ge 0}`$ with $`f(p_f(A)\ker q)=0`$, then $`D`$ is monoform. This means every nonzero morphism into $`D`$ from a subrepresentation of $`D`$ is injective.

**Proof.** The kernel of $`q`$ is $`A`$-stable. Apply the lemma on annihilators at finite order, using finite generation to give finite codimension at each order. The graph criterion applied with the resulting polynomials gives monoformness. $`\square`$
