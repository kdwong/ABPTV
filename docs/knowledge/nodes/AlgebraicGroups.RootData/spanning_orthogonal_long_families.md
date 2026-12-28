---
id: root_data.spanning_orthogonal_long_families
title: Spanning orthogonal long-root families in standard coordinates
kind: proposition
status: proved
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.standard_coordinate_root_sets
  - root_data.root_form_and_positive_definiteness
  - root_data.crystallographic_and_reduced
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.SpanningLongRootFamilies
  declarations:
    - Langlands.RootData.exists_spanning_orthogonal_maximal_family_of_rootSetC
    - Langlands.RootData.exists_spanning_orthogonal_maximal_family_of_rootSetB_even
    - Langlands.RootData.exists_spanning_orthogonal_maximal_family_of_rootSetF4
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Spanning orthogonal long-root families in standard coordinates

Let $`P`$ be a finite real crystallographic root pairing with roots in
$`V`$, let $`B`$ be a positive invariant root form taking integral
values on the root lattice, and let $`(e_i)_{i\in I}`$ be a finite
basis of $`V`$ satisfying

$$
B(e_i,e_j)=c\delta_{ij},\qquad c>0.
$$

Squared root lengths are measured by $`B`$.

**Proposition (Type C coordinates).** If the root set of $`P`$ is
$`R_C(e)`$, then the family $`S=\lbrace2e_i:i\in I\rbrace`$ consists of
mutually orthogonal roots of maximal squared length and spans $`V`$.

**Proof.** Each $`2e_i`$ belongs to $`R_C(e)`$, so it is an actual
root of $`P`$. Its squared length is $`4c`$, whereas every root of
$`R_C(e)`$ has squared length at most $`4c`$. For distinct indices,
$`B(2e_i,2e_j)=4B(e_i,e_j)=0`$. Finally,
$`e_i=\tfrac12(2e_i)`$, so the family spans $`V`$.
This completes the proof. $`\square`$

**Proposition (Even-rank type B coordinates).** Suppose that the basis
is indexed by $`J\times\lbrace0,1\rbrace`$ and that the root set of $`P`$ is
$`R_B(e)`$. There is a spanning orthogonal family of roots of maximal
squared length.

**Proof.** For each $`j\in J`$, take

$$
u_j=e_{j,0}+e_{j,1},\qquad v_j=e_{j,0}-e_{j,1}.
$$

These are roots of squared length $`2c`$, which is maximal by the
coordinate length bound. The two roots on one coordinate pair are
orthogonal, and roots on different coordinate pairs are orthogonal.
The identities

$$
e_{j,0}=\tfrac12(u_j+v_j),\qquad
e_{j,1}=\tfrac12(u_j-v_j)
$$

prove that the family spans. $`\square`$

**Proposition (Type F4 coordinates).** Suppose that the basis has four
members and that the root set of $`P`$ is $`R_{F_4}(e)`$. There is a
spanning orthogonal family of roots of maximal squared length.

**Proof.** Divide the four basis vectors into two pairs and take the
sum and difference on each pair. All four selected roots belong to
$`R_B(e)\subseteq R_{F_4}(e)`$ and have squared length $`2c`$. Every
root of $`R_{F_4}(e)`$, including every signed half-sum, has squared
length at most $`2c`$. Orthogonality and spanning follow from the same
identities as in the preceding proposition. $`\square`$

The orthogonality asserted here is orthogonality for the original root
pairing. Its equivalence with vanishing of $`B`$ follows from the
root-form identity

$$
2B(\alpha,\beta)=\langle\alpha,\beta^\vee\rangle B(\beta,\beta).
$$
