---
id: harish_chandra.head_multiplicity
title: Multiplicity one of the irreducible head
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.simple_image
- harish_chandra.dual_separation
- harish_chandra.compact_lift
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.HeadMultiplicity
  declarations:
  - Langlands.HarishChandra.head_multiplicity
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Multiplicity one of the irreducible head

**Theorem.** Let $`X`$ be an algebraic $`(\mathfrak g,K)`$-module with finite contragredient $`X^\vee`$, $`T:X\to Y`$ a morphism with greatest proper kernel $`N`$, and $`J=T(X)`$. Suppose that a function $`L:X\times X^\vee\to\mathbb C`$ has the following properties.

1. Equal matrix coefficients on all words in $`K`$ and $`\mathfrak g`$ have equal values of $`L`$.
2. $`L(w,g)=0`$ for $`w\in N`$ and $`g\in X^\vee`$.
3. There exist $`v\in X`$ and $`f\in X^\vee`$ with $`f(N)=0`$ and $`L(v,f)\ne0`$.

Then $`\mathrm{Hom}_{(\mathfrak g,K)}(C,J)=0`$ for every proper submodule $`C\subset X`$. In particular, if $`X`$ has finite length, $`J`$ occurs in $`X`$ with multiplicity one.

**Proof.** Write $`q:X\to J`$ for the map induced by $`T`$. If a morphism $`b:C\to J`$ is nonzero, it is surjective by simplicity. Choose $`w\in C`$ with $`b(w)=q(v)`$. By complete reducibility for $`K`$, choose a $`K`$-equivariant retraction $`r:X\to C`$ and a $`K`$-endomorphism $`A`$ of $`X`$ with $`qA=br`$. Put $`g=f\circ A\in X^\vee`$. For each word $`d`$ one has $`q(A d w)=b(d w)=d q(v)=q(dv)`$. Thus $`g(dw)=f(dv)`$. Since $`w\in C\subset N`$, the first two properties give $`L(v,f)=L(w,g)=0`$, a contradiction. If another composition factor of $`X`$ were isomorphic to $`J`$, the sequence $`0\to N\to X\to J\to0`$ would exhibit $`J`$ as a quotient of a submodule of $`N`$. $`\square`$
