---
id: harish_chandra.sequence_operator
title: Applying a functional to compact intertwining operators
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.sequence_coefficients
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.SequenceOperator
  declarations:
  - Langlands.HarishChandra.Formal.sequence_operator
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Applying a functional to compact intertwining operators

**Proposition.** Under the compact hypotheses of the lemma on
sequences, every linear functional $`\varphi`$ on the sequence
space defines a compact equivariant linear map $`T:V\to W`$ by
$`f(Tv)=\varphi((f(F_n v))_n)`$ for all $`v\in V`$ and $`f\in W^*`$.

**Proof.** The lemma furnishes the vector $`Tv`$ for every $`v`$.
The algebraic dual separates vectors, so the equations imply
linearity in $`v`$. To check equivariance replace $`v`$ by $`kv`$ and
use the equation at $`v`$ with $`f\circ k`$. $`\square`$
