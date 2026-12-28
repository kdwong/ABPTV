---
id: harish_chandra.invariant_pairing
title: Invariant pairings with an admissible algebraic module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.simple_socle
- harish_chandra.dual_evaluation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.InvariantPairing
  declarations:
  - Langlands.HarishChandra.dual_of_pairing
  - Langlands.HarishChandra.evaluation_of_pairing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Invariant pairings with an admissible algebraic module

**Proposition.** Let $`X`$ and $`Y`$ be algebraic $`(\mathfrak g,K)`$-modules,
with $`X`$ admissible. Suppose $`B\colon Y\times X\to\mathbb C`$ is bilinear,
nondegenerate on both sides, and invariant in the sense that

$$
 B(ky,x)=B(y,k^{-1}x),\qquad B(Ay,x)=-B(y,Ax)
$$

for every $`k\in K`$ and $`A\in\mathfrak g`$. Then $`y\mapsto B(y,-)`$ is an
isomorphism $`Y\simeq X^\vee`$ onto the finite contragredient.

**Proof.** Compact equivariance carries finite-dimensional compact
submodules to finite-dimensional submodules of the dual. Hence the map
takes values in $`X^\vee`$. The second identity gives infinitesimal
equivariance. The map is injective by nondegeneracy on $`Y`$. Suppose the
image is proper. A nonzero element of the finite double dual then
annihilates it by separation. By [[node:harish_chandra.simple_socle|finite biduality]]
this element is evaluation at some $`x\in X`$. Thus $`B(y,x)=0`$ for all
$`y\in Y`$, so $`x=0`$, a contradiction. $`\square`$

**Corollary.** If a parabolic map $`p\colon Y\to D`$ has translates
separating $`Y`$, then there is a parabolic map $`\delta\colon X^\vee\to D`$
with translates separating $`X^\vee`$.

**Proof.** Compose $`p`$ with the inverse of the preceding isomorphism.
The inverse intertwines all translates and is injective. $`\square`$
