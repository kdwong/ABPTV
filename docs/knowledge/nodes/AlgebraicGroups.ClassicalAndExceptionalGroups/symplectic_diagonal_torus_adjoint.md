---
id: classical_and_exceptional_groups.symplectic_diagonal_torus_adjoint
title: The diagonal symplectic torus on infinitesimal matrices
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.symplectic_diagonal_torus
- classical_and_exceptional_groups.symplectic_scheme_tangent_matrices
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticDiagonalTorusAdjoint
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.symplecticDiagonalTorus_conj_entry
  - Langlands.ClassicalAndExceptionalGroups.symplecticDiagonalTorus_conj_dualNumber_entry
verification:
  alignment: pending
---

# The diagonal symplectic torus on infinitesimal matrices

**Proposition.** Let $K$ be a field, let $A$ be a commutative
$K$-algebra, and write $T$ for the standard diagonal torus of
$\operatorname{Sp}_{2r,K}$. Let $w_p\in\mathbb Z^r$ denote the
weight of its defining representation at position $p$, with
weights $e_i$ and $-e_i$ in the two blocks. For $t\in T(A)$,
conjugation by the image of $t$ multiplies the $(p,q)$ entry of
a matrix by the evaluation of $w_p-w_q$ at $t$. The same formula
holds for the infinitesimal coefficient at $(p,q)$ when conjugating
a point over $A[\varepsilon]/(\varepsilon^2)$ by the constant lift
of the image of $t$.

**Proof.** Write $e:K[\mathbb Z^r]\to A$ for the algebra homomorphism
corresponding to $t$, and write $[w]$ for the monomial of exponent $w$.
The matrix of $t$ is diagonal with entries $e([w_p])$. Its inverse
has entries $e([-w_p])$ since $[w_p][-w_p]=1$. Thus conjugation
sends an entry $X_{pq}$ to
$e([w_p])X_{pq}e([-w_q])=e([w_p-w_q])X_{pq}$.
The comparison on points over dual numbers identifies conjugation
by the constant lift with matrix conjugation on the infinitesimal
coefficient. $\square$
