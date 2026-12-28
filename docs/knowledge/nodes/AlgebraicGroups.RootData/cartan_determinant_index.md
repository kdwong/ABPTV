---
id: root_data.cartan_determinant_index
title: An index bound from the Cartan determinant
kind: theorem
status: proved
primary_topic: AlgebraicGroups.RootData
topics:
- AlgebraicGroups.RootData
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.RootData.CartanDeterminantIndex
  declarations:
  - Langlands.RootData.finite_quotient_range_and_card_le_of_comp_eq_toLin
  - Langlands.RootData.finite_and_card_le_of_trivial_on_range
  - Langlands.RootData.det_cartanMatrix_eq_of_hasCartanType
verification:
  alignment: pending
---

# An index bound from the Cartan determinant

**Proposition.** Let $`I`$ be a finite set and $`X`$ an abelian group. Suppose $`a\colon\mathbb Z^I\to X`$ and $`p\colon X\to\mathbb Z^I`$ are homomorphisms, $`p`$ is injective, and the matrix $`M`$ of $`p\circ a`$ has nonzero determinant. Then $`X/a(\mathbb Z^I)`$ is finite of order at most $`|\det M|`$.

**Proof.** If $`p(x)=p(a(v))`$ for some $`v\in\mathbb Z^I`$, injectivity gives $`x=a(v)`$. Consequently $`p`$ induces an injection of $`X/a(\mathbb Z^I)`$ into the cokernel of $`M`$. The integer determinant index formula gives order $`|\det M|`$ for this cokernel. $`\square`$

**Corollary.** Let $`L`$ be a subgroup of an abelian group $`X`$ such that
$`[X:L]\le2`$, and let $`k`$ be a field. The group of characters
$`X\to k^\times`$ that are trivial on $`L`$ has order at most $`[X:L]`$.

**Proof.** Each character factors through $`X/L`$. The quotient is cyclic,
so a character is determined by its value on a generator. This value is
a root of unity of order dividing $`[X:L]`$. There are at most $`[X:L]`$
such roots in $`k`$. $`\square`$

**Lemma.** If a base has Cartan type $`t`$, its Cartan matrix has the
same determinant as the standard Cartan matrix of $`t`$.

**Proof.** By the definition of Cartan type, the two matrices differ by
the same permutation of rows and columns. The product of the two
permutation signs is one. $`\square`$
