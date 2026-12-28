---
id: harish_chandra.compact_pairing
title: The nondegenerate pairing of compact inductions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.average_separation
- harish_chandra.finite_transpose
- harish_chandra.induction_compact_equiv
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CompactPairing
  declarations:
  - Langlands.HarishChandra.Parabolic.lift_of_sections
  - Langlands.HarishChandra.Parabolic.compact_pairing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The nondegenerate pairing of compact inductions

**Lemma.** Suppose $`p\colon X\to E`$ is a compact Levi map for a
$`K`$-module whose compact translates of $`p`$ separate $`X`$ and give all
regular compact sections. Let $`U`$ be any rational $`K`$-module. Each
$`H`$-map $`b\colon U\to E`$ lifts to a $`K`$-map $`a\colon U\to X`$ with
$`pa=b`$.

**Proof.** For each $`u`$ the function $`k\mapsto b(ku)`$ is a regular
compact section by rationality. Take $`a(u)`$ to be the unique vector
with these compact values. Linearity and equivariance follow by
evaluating on all compact translates. $`\square`$

**Theorem.** Let $`H\to K`$ be an algebraic homomorphism of reductive
groups. Suppose $`E`$ is an admissible algebraic module for a pair with
compact group $`H`$. Let $`X,Y`$ be rational $`K`$-modules realizing the
spaces of compact sections for $`E`$ and $`E^\vee`$ by evaluations $`p,p'`$,
respectively. The compact average of the pairing

$$
 Q(y\otimes x)=(p'y)(px)
$$

is nondegenerate on both sides.

**Proof.** For a finite-dimensional compact submodule $`U\subset X`$ and
an $`H`$-map $`b\colon E\to U`$, the
[[node:harish_chandra.finite_transpose|finite transpose]] gives an
$`H`$-map $`U^*\to E^\vee`$. Lift this map to $`Y`$ by the lemma.
The resulting map satisfies precisely the identity needed in the
[[node:harish_chandra.average_separation|separation proposition]].
This proves nondegeneracy on $`X`$. Interchange the factors and use
finite biduality for $`E`$ to lift the transpose of an $`H`$-map
$`E^\vee\to U`$ to $`X`$. The same proposition gives nondegeneracy on $`Y`$.
$`\square`$
