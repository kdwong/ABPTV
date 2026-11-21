---
id: classical_and_exceptional_groups.symplectic_diagonal_centralizer
title: The universal diagonal symplectic matrix and its centralizer
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticDiagonalCentralizer
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.commute_symplecticUniversalDiagonal_iff
  - Langlands.ClassicalAndExceptionalGroups.exists_symplecticDiagonalMatrix_iff
verification:
  alignment: pending
---

# The universal diagonal symplectic matrix and its centralizer

**Proposition.** Let $A$ be a commutative ring, let $r\geq0$, and let
$e_i$ be the coordinate basis of $\mathbb Z^r$. Put
$D=\operatorname{diag}(t_1,\ldots,t_r,t_1^{-1},\ldots,t_r^{-1})$
over the group algebra $A[\mathbb Z^r]$, where $t_i$ is the monomial
of $e_i$. A matrix over $A$ commutes with $D$ after scalar extension
if and only if it is diagonal. A diagonal symplectic matrix over $A$
is of the form
$\operatorname{diag}(a_1,\ldots,a_r,a_1^{-1},\ldots,a_r^{-1})$
for units $a_i\in A^\times$.

**Proof.** Write $t^{w_i}$ for the diagonal entries of $D$, so the
$w_i$ are the distinct weights $e_j$ and $-e_j$. For an off-diagonal
entry $g_{ij}$ of a commuting matrix, the commutation equation gives
$g_{ij}t^{w_j}=g_{ij}t^{w_i}$. Comparing the coefficient of the
monomial $t^{w_i}$ gives $g_{ij}=0$. Conversely, diagonal matrices
commute. In the symplectic equation, the pairing of the $i$th
coordinate in the first block with the $i$th coordinate in the second
block forces the product of the corresponding diagonal entries to
be $1$. Thus they are units inverse to each other. $\square$
