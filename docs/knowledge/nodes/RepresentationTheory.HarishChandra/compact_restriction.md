---
id: harish_chandra.compact_restriction
title: Compact restriction and admissibility of algebraic induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_induction
- harish_chandra.finite_multiplicity
- harish_chandra.pair_actions
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRestriction
  declarations:
  - Langlands.HarishChandra.compact_separation
  - Langlands.HarishChandra.admissible_of_evaluation
  - Langlands.HarishChandra.Parabolic.finite_multiplicities
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact restriction and admissibility of algebraic induction

**Theorem.** Let $`P`$ be a parabolic with Levi $`L`$, put $`H=K\cap L`$,
and assume $`\mathfrak g=\mathfrak p+\mathfrak k`$.
Suppose $`X`$ is a $`(\mathfrak g,K)`$-module and $`q\colon X\to E`$ commutes
with $`\mathfrak p`$. If the simultaneous translates of $`q`$ separate $`X`$,
the compact translates alone separate $`X`$.

**Proof.** Put $`S=\lbrace v\in X:q(kv)=0\space\text{for all }k\in K\rbrace`$.
It is invariant under $`K`$. For $`v\in S`$ every coefficient
$`k\mapsto f(q(kv))`$ is zero as a regular function, and differentiation
gives $`q(Zv)=0`$ for $`Z\in\mathfrak k`$. Write
$`\mathrm{Ad}(k)Y=Y_P+Z`$ with $`Y_P\in\mathfrak p`$ and
$`Z\in\mathfrak k`$. Then

$$
 q(kYv)=q(Y_Pkv)+q(Zkv)=Y_Pq(kv)+0=0.
$$

Hence $`S`$ is stable under both actions and equals zero by the separation
hypothesis. $`\square`$

**Lemma.** Let $`i\colon H\to K`$ be an algebraic homomorphism, with
$`H`$ reductive. Let $`X`$ be a $`K`$-module and $`E`$ an $`H`$-module with
finite multiplicities. If $`q\colon X\to E`$ intertwines $`H`$ and its
$`K`$-translates separate $`X`$, then $`X`$ has finite multiplicities for $`K`$.

**Proof.** For a finite rational $`K`$-module $`U`$, composition with $`q`$
embeds $`\mathrm{Hom}_K(U,X)`$ in $`\mathrm{Hom}_H(U,E)`$ by
separation. The latter is finite dimensional by restriction of
rational representations and
[[node:harish_chandra.finite_multiplicity|finite multiplicity]]. $`\square`$

**Corollary.** Suppose $`H`$ is reductive and its inclusion in $`K`$ is
algebraic. If $`E`$ has finite multiplicities for $`H`$, then normalized
algebraic induction $`X=I_P(E,\nu)`$ has finite multiplicities for $`K`$.

**Proof.** For each finite rational $`K`$-module $`U`$, evaluation induces

$$
 \mathrm{Hom}_K(U,X)\longrightarrow\mathrm{Hom}_H(U,E).
$$

It is injective by the theorem and
[[node:harish_chandra.pair_induction|separation by all translates]].
Restriction preserves rationality. The target is finite-dimensional by
[[node:harish_chandra.finite_multiplicity|finite multiplicity]]. $`\square`$
