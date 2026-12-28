---
id: classical_and_exceptional_groups.symplectic_chart_generation
title: Products of two matrices in the symplectic block chart
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.symplectic_block_chart
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticChartGeneration
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.exists_symplectic_lower_shear_to_block_chart
  - Langlands.ClassicalAndExceptionalGroups.exists_symplectic_block_chart_mul
verification:
  alignment: pending
---

# Products of two matrices in the symplectic block chart

**Proposition.** Let $`k`$ be a field and $`r\geq0`$. For every
$`g\in\mathrm{Sp}_{2r}(k)`$ there is a symmetric $`r\times r`$ matrix
$`Q`$ over $`k`$ such that $`g s(Q)`$ belongs to the block chart, where

$$
s(Q)=\begin{pmatrix} I_r&0\\ Q&I_r \end{pmatrix}.
$$

Consequently every element of $`\mathrm{Sp}_{2r}(k)`$ is a
product of two elements in the block chart.

**Proof.** Let $`A,B`$ be the two upper blocks of $`g`$. The symplectic
equations give $`AB^{\mathsf T}=BA^{\mathsf T}`$ and
$`AY+BZ=I_r`$, where $`Y`$ is the transpose of the lower-right block
and $`Z`$ is the negative transpose of the lower-left block.
The upper-left block of $`g s(Q)`$ is $`A+BQ`$.

Choose invertible matrices $`L,V`$ with $`D=LBV`$ diagonal and set
$`A'=LAV^{-\mathsf T}`$. Then $`A'D=D(A')^{\mathsf T}`$, and
$`A'Y'+DZ'=I_r`$ for $`Y'=V^{\mathsf T}YL^{-1}`$ and
$`Z'=V^{-1}ZL^{-1}`$. If $`Q'`$ is symmetric and $`A'+DQ'`$ is invertible,
then $`Q=VQ'V^{\mathsf T}`$ is symmetric and
$`L(A+BQ)V^{-\mathsf T}=A'+DQ'`$. It therefore suffices to solve the
problem in the diagonal coordinates.

Write $`A,Y,Z`$ for $`A',Y',Z'`$ in these coordinates. Let $`E`$ be the
diagonal matrix of reciprocals of the entries of $`D`$, with reciprocal
$`0`$ at zero entries, and put $`P=DE=ED`$, $`N=I_r-P`$. The equation
$`AD=DA^{\mathsf T}`$ implies
$`EAP=PA^{\mathsf T}E`$ and $`PAP=AP`$. Thus $`Q'=E-EAP`$ is symmetric and
$`F=A+DQ'=AN+P`$. We have $`FP=P`$ and $`FN=AN`$ because $`P^2=P`$.
Moreover $`NAP=0`$ and $`ND=0`$, so multiplying $`AY+DZ=I_r`$ on the
left by $`N`$ gives $`NANY=N`$. Consequently

$$
F(NY+P-PANY)=P+NANY=I_r.
$$

This proves that $`F`$ is invertible. Finally,
$`g=(g s(Q))s(-Q)`$ and the upper-left block of $`s(-Q)`$ is $`I_r`$.
The two factors belong to the block chart by the
[[node:classical_and_exceptional_groups.symplectic_block_chart|symplectic block factorization]].
$`\square`$
