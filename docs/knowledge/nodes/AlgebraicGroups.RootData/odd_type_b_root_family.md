---
id: root_data.odd_type_b_root_family
title: A spanning root family with a short member in odd type B
kind: proposition
status: proved
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.standard_coordinate_root_sets
  - root_data.root_form_and_positive_definiteness
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.OddTypeBRootFamily
  declarations:
    - Langlands.RootData.exists_spanning_orthogonal_family_with_short_of_rootSetB_odd
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A spanning root family with a short member in odd type B

Let $`P`$ be a finite real crystallographic root pairing whose root set
is the [[node:root_data.standard_coordinate_root_sets|standard type-B root set]]
$`R_B(e)`$. Suppose that the coordinate basis is indexed by
$`(J\times\lbrace0,1\rbrace)\sqcup\lbrace*\rbrace`$, where $`J`$ is finite and nonempty,
and that a positive invariant root form satisfies
$`B(e_i,e_j)=c\delta_{ij}`$, with $`c>0`$.

**Proposition.** There is a spanning orthogonal family $`S`$ containing
the strictly short root $`v=e_*`$. Every other member of $`S`$ has
maximal squared length. Both root lengths occur in $`S`$, and every
root has the same squared length as some member of $`S`$.

**Proof.** Take

$$
S=\lbrace e_{j,0}+e_{j,1},\space e_{j,0}-e_{j,1}:j\in J\rbrace\cup\lbrace e_*\rbrace.
$$

The roots on coordinate pairs have squared length $`2c`$, while
$`v`$ has squared length $`c`$. All roots have squared length either
$`c`$ or $`2c`$, so the paired roots have maximal length. Since
$`J\ne\varnothing`$, a paired root exists and is longer than $`v`$.
Orthogonality follows from the coordinate form. Each paired coordinate
vector is half the sum or half the difference of its two selected
roots, and the remaining basis vector is $`v`$. Thus $`S`$ spans.
This proves all the assertions. $`\square`$
