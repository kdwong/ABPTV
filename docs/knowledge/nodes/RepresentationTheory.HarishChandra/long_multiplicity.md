---
id: harish_chandra.long_multiplicity
title: Multiplicity one from the opposite parabolic functional
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.head_multiplicity
- harish_chandra.long_operator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LongMultiplicity
  declarations:
  - Langlands.HarishChandra.long_multiplicity
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Multiplicity one from the opposite parabolic functional

**Theorem.** Let $`T:X\to Y`$ be a homomorphism of pair modules with greatest proper kernel $`N`$. Suppose that $`p:Y\to E`$ intertwines the restriction to an acting monoid $`B`$ with an irreducible representation on $`E`$, and that its translates separate points of $`Y`$. Let $`e:X^\vee\to E^*`$ be linear with translates separating $`X^\vee`$. Suppose that the scalar

$$
L(v,f)=e(f)(p(Tv))
$$

depends only on the matrix coefficient $`d\mapsto f(dv)`$ on words in the compact and Lie actions. Then for every proper submodule $`C`$ of $`X`$ every homomorphism $`C\to T(X)`$ vanishes.

**Proof.** Since $`T\ne0`$, separation implies $`pT\ne0`$, so $`pT`$ is onto by irreducibility. Choose a nonzero finite functional annihilating $`N`$. Some translate $`f`$ of this functional satisfies $`e(f)\ne0`$ and still annihilates $`N`$. Surjectivity gives $`v`$ with $`e(f)(p(Tv))\ne0`$. The assertion follows from [[node:harish_chandra.head_multiplicity|multiplicity one of the head]]. $`\square`$
