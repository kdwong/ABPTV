---
id: unitary_shimura.algebraic_weyl_factorization
title: Weyl factorization and the irreducible long image for all standard modules
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_standard_system
- harish_chandra.harish_chandra_equiv
- harish_chandra.head_range
- harish_chandra.intrinsic_image
- unitary_shimura.induced_weyl_product
- unitary_shimura.weyl_chambers
- unitary_shimura.opposite_chambers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.AlgebraicWeylFactorization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.algebraic_weyl_factorization
---

# Weyl factorization and the irreducible long image for all standard modules

**Theorem.** Let $`P=LN`$ and $`\bar P=L\bar N`$ be opposite
parabolics with the compatible real and restricted root
decompositions of the preceding theorem. Let $`E`$ be any irreducible
unitarizable Harish-Chandra module of the Levi, tempered in the
ordinary exponent criterion. Let $`\nu`$ be a character with real
part $`\xi`$ strictly positive outside the Levi and zero on
the Levi coroots. For every chamber $`i`$ write $`U_i`$ for the
normalized algebraic induction from the corresponding parabolic,
with the fixed inducing representation and character.

Each $`U_i`$, the head of the initial induction, and the socle
of the final induction are Harish-Chandra modules.
There are intertwining operators $`T_{ij}:U_i\to U_j`$ with
$`T_{ii}=1`$, nonzero on increasing intervals, such that
$`T_{ik}=T_{jk}T_{ij}`$ for $`i\leq j\leq k`$. Suppose
$`w_0=1`$, $`w_{j+1}=v_jw_j`$, each partial product takes the simple
Levi roots to simple roots, and
$`\ell(w_n)=\sum_{j<n}\ell(v_j)`$. If $`Q_j`$ is the chamber of
$`w_j`$, then

$$
 T_{Q_0Q_n}=T_{Q_{n-1}Q_n}\cdots T_{Q_0Q_1}.
$$

For the two extreme chambers $`s,t`$ the operator $`T_{st}`$ is
nonzero, its kernel is the radical of $`U_s`$ and its image
is the irreducible socle of $`U_t`$. It induces the canonical
isomorphism from the head of $`U_s`$ to that socle, spans the
entire space of intertwiners $`U_s\to U_t`$, and identifies every
simple quotient of $`U_s`$ uniquely with its image over $`U_s`$.

**Proof.** Apply the rational system theorem at the specified
character and transport its operators to the normalized algebraic
inductions by their evaluation maps. Their specialization is
taken at the given $`\nu`$. Transport admissibility and finite
generation under these isomorphisms, and use stability under
subquotients. The preceding proposition supplies all
the asserted identities and the universal property. $`\square`$
