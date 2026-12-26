---
id: classical_and_exceptional_groups.symplectic_block_chart
title: Block factorization of symplectic matrices
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticBlockChart
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.symplecticBlockChartMatrix_mem
  - Langlands.ClassicalAndExceptionalGroups.symplecticBlockChart_recover
verification:
  alignment: pending
---

# Block factorization of symplectic matrices

**Proposition.** Let $`R`$ be a commutative ring and let $`r\geq0`$. Let


$$
J=\begin{pmatrix}0&-I_r\\ I_r&0\end{pmatrix}.
$$

For any
$`A\in\mathrm{GL}_r(R)`$ and symmetric $`r\times r`$ matrices $`P,Q`$
over $`R`$, the matrix

$$
\begin{pmatrix}A&AQ\\ PA&A^{-\mathsf T}+PAQ\end{pmatrix}
$$

preserves $`J`$. Conversely, every matrix


$$
X=\begin{pmatrix}A&B\\ C&D\end{pmatrix}
$$

preserving $`J`$ with $`A`$
invertible has this form for the unique symmetric matrices
$`P=CA^{-1}`$ and $`Q=A^{-1}B`$.

**Proof.** The displayed matrix is the product of


$$
\begin{pmatrix}I_r&0\\ P&I_r\end{pmatrix},
$$


$`\mathrm{diag}(A,A^{-\mathsf T})`$, and


$$
\begin{pmatrix}I_r&Q\\0&I_r\end{pmatrix},
$$

each preserving $`J`$.
Conversely, the block equations for $`X^{\mathsf T}JX=J`$ give
$`A^{\mathsf T}C=C^{\mathsf T}A`$,
$`A^{\mathsf T}D-C^{\mathsf T}B=I_r`$, and
$`B^{\mathsf T}D=D^{\mathsf T}B`$. The first implies $`P=P^{\mathsf T}`$.
The second gives $`D=A^{-\mathsf T}+PB`$. Substitution in the third and
cancellation of $`B^{\mathsf T}PB`$ yield
$`B^{\mathsf T}A^{-\mathsf T}=A^{-1}B`$, so $`Q=Q^{\mathsf T}`$.
The upper-right and lower-left blocks force the stated values of $`Q`$
and $`P`$. $`\square`$
