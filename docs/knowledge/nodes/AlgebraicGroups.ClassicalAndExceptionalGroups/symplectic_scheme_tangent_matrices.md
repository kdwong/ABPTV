---
id: classical_and_exceptional_groups.symplectic_scheme_tangent_matrices
title: Infinitesimal matrices of the symplectic scheme
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.symplectic_scheme_points
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeTangentMatrices
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.symplecticTangentMatrixEquiv
  - Langlands.ClassicalAndExceptionalGroups.symplecticTangentMatrixEquiv_apply
  - Langlands.ClassicalAndExceptionalGroups.symplecticDualNumberPoint_conj_snd
verification:
  alignment: pending
---

# Infinitesimal matrices of the symplectic scheme

**Proposition.** Let $R$ be a commutative ring, $A$ a commutative
$R$-algebra, and $r\geq 0$. Set $D=A[\varepsilon]/(\varepsilon^2)$
and let $J$ be the standard alternating matrix of size $2r$.
The points of $\operatorname{Sp}_{2r,R}(D)$ specializing to the
identity under the augmentation $D\to A$ are in bijection with
$\mathfrak{sp}_{2r}(A)$. The bijection takes the point with
matrix $I+\varepsilon X$ to $X$.
For $g\in\operatorname{Sp}_{2r,R}(A)$, conjugation by its constant
lift to $D$ acts on the infinitesimal coefficient by
$X\mapsto gXg^{-1}$.

**Proof.** The matrix point equivalence carries the augmentation
to reduction of each matrix entry. A matrix reducing to the
identity therefore has the unique form $I+\varepsilon X$.
The coefficient of $\varepsilon$ in
$(I+\varepsilon X)^{\mathsf T}J(I+\varepsilon X)$ is
$X^{\mathsf T}J+JX$. This vanishes precisely when
$X\in\mathfrak{sp}_{2r}(A)$, and the constant coefficient is $J$.
Thus every such $X$ gives a unique point over $D$ specializing to
the identity. The multiplication law for matrix points identifies
conjugation by the constant lift of $g$ with ordinary matrix
conjugation, which gives the asserted coefficient. $\square$
