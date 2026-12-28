---
id: harish_chandra.affine_fibres
title: Regular functions constant on affine fibres
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.AffineFibres
  declarations:
  - Langlands.HarishChandra.Orbit.maximal_point
  - Langlands.HarishChandra.Orbit.nilpotent_of_points
  - Langlands.HarishChandra.Orbit.nilpotent_difference
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular functions constant on affine fibres

**Lemma.** Let $`A\subset B`$ be finitely generated commutative
algebras over an algebraically closed field $`k`$. For $`f\in B`$,
suppose any two $`k`$-points of $`B`$ which agree on $`A`$ have equal
values on $`f`$. Then $`f\otimes1-1\otimes f`$ is nilpotent in
$`B\otimes_A B`$.

**Proof.** Every $`k`$-point of the tensor product restricts to two
such points, so the difference vanishes there. The tensor product is
of finite type over $`k`$. By the Nullstellensatz every maximal ideal
is the kernel of a $`k`$-point and their intersection is the
nilradical. $`\square`$
