---
id: classical_and_exceptional_groups.symplectic_diagonal_torus
title: The diagonal split torus of the symplectic group
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- tori.diagonal_weight_embedding
- classical_and_exceptional_groups.bilinear_stabilizer_scheme
- classical_and_exceptional_groups.symplectic_diagonal_centralizer
- classical_and_exceptional_groups.symplectic_scheme_points
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticDiagonalTorus
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.symplecticDiagonalTorusInclusion
  - Langlands.ClassicalAndExceptionalGroups.symplecticDiagonalTorus_isSplit
  - Langlands.ClassicalAndExceptionalGroups.symplecticDiagonalTorusInclusion_isClosedImmersion
  - Langlands.ClassicalAndExceptionalGroups.symplecticDiagonalTorusInclusion_point_matrix
  - Langlands.ClassicalAndExceptionalGroups.symplecticDiagonalTorusInclusion_range_iff
  - Langlands.ClassicalAndExceptionalGroups.symplecticDiagonalTorusInclusion_centralizer
verification:
  alignment: pending
---

# The diagonal split torus of the symplectic group

**Proposition.** Let $k$ be a field and $r\geq0$. There is a closed
immersion from the split torus $T=\operatorname{Spec} k[\mathbb Z^r]$
into $\operatorname{Sp}_{2r,k}$ with diagonal weights $e_i$ and
$-e_i$ on the respective blocks, where $e_i$ is the coordinate basis
of $\mathbb Z^r$. For each commutative $k$-algebra $A$, its image on
$A$-points consists of all diagonal symplectic matrices. An
$A$-point of the symplectic group lies in this image if and only if
its image in $\operatorname{Sp}_{2r,k}(B)$ commutes with every
point of $T(B)$ for every commutative $A$-algebra $B$.

**Proof.** The indicated weights generate $\mathbb Z^r$, so the
[[node:tori.diagonal_weight_embedding|diagonal representation]]
gives a surjective Hopf algebra morphism from the general linear
coordinate algebra to $k[\mathbb Z^r]$. The corresponding universal
diagonal matrix preserves the standard alternating form, since
entries in corresponding positions of the two blocks multiply to
$1$. The coordinate morphism therefore factors through the
[[node:classical_and_exceptional_groups.bilinear_stabilizer_scheme|stabilizer quotient]]
and the induced morphism remains surjective. Taking spectra gives
the closed immersion.

On points the morphism evaluates each monomial of the universal
diagonal matrix. Every diagonal symplectic matrix over $A$ has
diagonal entries $a_i,a_i^{-1}$ for units $a_i\in A^\times$.
The homomorphism evaluating the monomial of $(m_i)\in\mathbb Z^r$
at $\prod_i a_i^{m_i}$ realizes these entries. Finally, commutation
over all $A$-algebras includes commutation with the universal point
over $A[\mathbb Z^r]$. The
[[node:classical_and_exceptional_groups.symplectic_diagonal_centralizer|coefficient calculation]]
forces the original matrix to be diagonal. Conversely, two
diagonal matrices commute after every extension of scalars.
$\square$
