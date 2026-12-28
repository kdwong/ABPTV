---
id: harish_chandra.generic_fibre
title: A denominator avoiding a prescribed minimal prime
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.scalar_descent
- harish_chandra.affine_fibres
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericFibre
  declarations:
  - Langlands.HarishChandra.Orbit.field_at_minimal
  - Langlands.HarishChandra.Orbit.localized_scalar
  - Langlands.HarishChandra.Orbit.denominator
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A denominator avoiding a prescribed minimal prime

**Proposition.** Suppose $`A\subset B`$ are reduced finitely generated
algebras over an algebraically closed field of characteristic zero.
Fix any minimal prime $`\mathfrak p`$ of $`A`$. For any $`f\in B`$ constant
on the fibres over closed points of $`A`$ there is $`d\notin\mathfrak p`$
in $`A`$ with $`df\in A`$.

**Proof.** The maximal ideal of $`A_{\mathfrak p}`$ is its nilradical,
hence is zero. Apply scalar descent over this field to the localization
of $`B`$ at $`A\setminus\mathfrak p`$, which is reduced. The difference
of the two images of $`f`$ in the localized tensor square is nilpotent
by functoriality. Thus $`f/1=c/s`$ for $`c\in A`$, $`s\notin\mathfrak p`$.
There exists $`u\notin\mathfrak p`$ with $`u(sf-c)=0`$. Take $`d=us`$.
$`\square`$
