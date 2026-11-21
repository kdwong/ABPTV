---
id: unitary_shimura.type_a_matrix_casimir
title: Evaluation of the trace Casimir in type A
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.spherical_casimir_obstruction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCasimir
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCasimirCentral
  declarations:
  - Langlands.RealCoveringGroups.typeAMatrixCasimir
  - Langlands.RealCoveringGroups.typeAMatrixCasimir_evaluation
  - Langlands.RealCoveringGroups.typeAMatrixCasimir_evaluation_of_normalized_diagonal
  - Langlands.RealCoveringGroups.typeAMatrixPositiveRoots_halfSum_coordinate
  - Langlands.RealCoveringGroups.typeAMatrixCasimir_eq_cartanSignedQuadraticElement
  - Langlands.RealCoveringGroups.typeAMatrixCasimir_mem_center
verification:
  alignment: pending
---

# Evaluation of the trace Casimir in type A

Let $J$ be a finite linearly ordered set, and let
$\mathfrak g=\mathfrak{gl}(\mathbb R^J)$. Write $E_{ij}$ for the
matrix unit in row $i$ and column $j$. In the universal enveloping
algebra $U(\mathfrak g)$ define the trace Casimir by
$$
\Omega=\sum_{i,j\in J} E_{ij}E_{ji}.
$$
The trace pairing satisfies $\operatorname{tr}(E_{ij}E_{kl})=
\delta_{jk}\delta_{il}$, so the terms use trace-dual bases.

**Proposition.** The element $\Omega$ is central in $U(\mathfrak g)$.

**Proof.** For $X\in\mathfrak g$,
$[X,E_{ij}]=\sum_k X_{ki}E_{kj}-\sum_k X_{jk}E_{ik}$.
Expanding $[X,\Omega]$ by the Leibniz identity gives four sums. The
first and fourth cancel by interchanging $i,k$, and the second and
third cancel by interchanging $j,k$. Since the canonical images of
$\mathfrak g$ generate $U(\mathfrak g)$ as an algebra, $\Omega$ is
central. $\square$

**Proposition.** Let $V$ be a complex vector space,
$d\colon\mathfrak g\to\operatorname{End}_{\mathbb C}(V)$ a real Lie
algebra representation, and $d_U$ its extension to $U(\mathfrak g)$.
Suppose $\ell\colon V\to\mathbb C$ is complex-linear and
$a\colon J\to\mathbb C$ satisfies, for every $v\in V$,
$$
\ell(d(E_{ii})v)=a_i\ell(v)\quad(i\in J),
\qquad \ell(d(E_{ij})v)=0\quad(i<j).
$$
Then for all $v\in V$,
$$
\ell(d_U(\Omega)v)=
\left(\sum_i a_i^2-\sum_{i<j}(a_i-a_j)\right)\ell(v).
$$

**Proof.** The term $E_{ii}^2$ evaluates to $a_i^2\ell(v)$.
For $i<j$, the bracket identity $[E_{ij},E_{ji}]=E_{ii}-E_{jj}$ gives
$$
E_{ij}E_{ji}+E_{ji}E_{ij}=2E_{ij}E_{ji}-(E_{ii}-E_{jj}).
$$
The term with left factor $E_{ij}$ evaluates to zero, and the remaining
evaluation is $-(a_i-a_j)\ell(v)$. Summing over the diagonal and the
unordered pairs gives the result. $\square$

**Corollary.** Let $\rho$ be half the sum of the positive roots
$e_i-e_j$ for $i<j$, viewed in diagonal coordinates. If the diagonal
character is $a_i=\lambda_i+\rho_i$ for a real parameter $\lambda$, then
the multiplier above equals $\sum_i(\lambda_i^2-\rho_i^2)$.

**Proof.** The coefficient of $a_i$ in $\sum_{i<j}(a_i-a_j)$
is $2\rho_i$. For each $i$,
$(\lambda_i+\rho_i)^2-2\rho_i(\lambda_i+\rho_i)=\lambda_i^2-\rho_i^2$.
Summation proves the formula. $\square$

**Proposition.** In the actual finite set of linear functionals
$\{e_i-e_j\mid i<j\}$ on $\mathbb R^J$, the half-sum evaluates on
the $k$-th coordinate vector to $\rho_k$.

**Proof.** Evaluation on the coordinate vectors recovers the positive
and negative endpoints of each root. The finite sums over the ordered
pairs $i<j$ and their associated roots therefore agree. On the $k$-th
coordinate vector the summands equal $1$ when $i=k$, $-1$ when $j=k$,
and zero otherwise. The resulting half-sum is $\rho_k$. $\square$

**Proposition.** For $i<j$ set $X_{ij}=(E_{ij}-E_{ji})/\sqrt{2}$
and $Y_{ij}=(E_{ij}+E_{ji})/\sqrt{2}$. Then in $U(\mathfrak g)$,
$$
\Omega=\sum_i E_{ii}^2+\sum_{i<j}Y_{ij}^2-\sum_{i<j}X_{ij}^2.
$$

**Proof.** For each $i<j$, expanding the squares in the given order
of multiplication gives $Y_{ij}^2-X_{ij}^2=E_{ij}E_{ji}+E_{ji}E_{ij}$.
Adding the diagonal terms yields $\Omega$. $\square$
