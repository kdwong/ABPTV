---
id: unitary_shimura.complex_torus_character_kernel
title: The common kernel of algebraic characters on complex points
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
- AlgebraicGroups.Tori
uses:
- root_data.cartan_determinant_index
- unitary_shimura.root_endpoint_and_weyl_comparisons
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexTorusCharacterValues
  declarations:
  - Langlands.RealCoveringGroups.finite_and_card_complexPoints_trivial_on_characters
verification:
  alignment: pending
---

# The common kernel of algebraic characters on complex points

**Proposition.** Let $`T`$ be a split real torus and $`I`$ a finite set.
Let $`(\chi_j)_{j\in I}`$ and $`(c_i)_{i\in I}`$ be algebraic characters and
cocharacters of $`T`$, respectively. Suppose the differentials
$`v_i=dc_i(1)`$ span the real Lie algebra of $`T`$. Write $`M_{ij}`$ for the
integer exponent of the composite $`\chi_j\circ c_i`$. If
$`1\le|\det M|\le2`$, the common kernel of the $`\chi_j`$ on $`T(\mathbb C)`$
is finite of order at most $`|\det M|`$.

**Proof.** Choose a diagonalization of $`T`$ and let $`X`$ denote the
resulting monomial lattice. The derivative of a character on $`v_i`$
equals the integer exponent of its composite with $`c_i`$. These
exponents define a homomorphism $`p\colon X\to\mathbb Z^I`$. It is
injective because the $`v_i`$ span and the differential determines an
algebraic character of a split real torus. If $`a\colon\mathbb Z^I\to X`$
sends the $`j`$-th basis vector to the monomial of $`\chi_j`$, then $`p a`$
has matrix $`M`$. The determinant bound gives
$`|X/a(\mathbb Z^I)|\le|\det M|`$. The points of $`T(\mathbb C)`$ are
distinguished by evaluation on the monomials of $`X`$. On the common
kernel of the $`\chi_j`$, these evaluations factor through
$`X/a(\mathbb Z^I)`$, so the character bound for a quotient of order at
most two applies. $`\square`$
