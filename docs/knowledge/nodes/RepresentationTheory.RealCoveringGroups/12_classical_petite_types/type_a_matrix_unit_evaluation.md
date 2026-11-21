---
id: unitary_shimura.type_a_matrix_unit_evaluation
title: Matrix-unit evaluation in the type A spherical principal series
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_spherical_inducing_character
- unitary_shimura.infinitesimal_character
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalMatrixUnitEvaluation
  declarations:
  - Langlands.RealCoveringGroups.typeASphericalDifferentiatedAction_matrixUnit_identity
verification:
  alignment: pending
---

# Matrix-unit evaluation in the type A spherical principal series

Let $J$ be a finite linearly ordered set. Write $G$ for the group of real
invertible matrices with rows and columns indexed by $J$, and $B$ for
its upper triangular subgroup. Let $P$ be the smooth compact-finite
scalar principal series, and write $d$ for its differentiated action.
We identify the real tangent Lie algebra of $G$ at the identity with
the real matrix Lie algebra. Let $\chi\colon\mathbb R^J\to\mathbb C$ be
the sum of the inducing parameter and the chosen positive half-sum.
The inducing character on $B$ is $b\mapsto\exp(\chi(\log|\operatorname{diag}b|))$.

**Proposition.** For $f\in P$ and $i,j\in J$ with $i\le j$,
$$
(d(E_{ij})f)(1)=
\begin{cases}
\chi(e_i)f(1), & i=j,\\
0, & i<j,
\end{cases}
$$
where $e_i$ is the $i$-th coordinate vector in $\mathbb R^J$.

**Proof.** Let $g(t)=I+a(t)E_{ij}$, where $a(t)=e^t-1$ for $i=j$ and
$a(t)=t$ for $i<j$. The determinant is $e^t$ or $1$, respectively,
and $g'(0)=E_{ij}$. Thus $g$ is a smooth curve in $B$ through the
identity. Its diagonal logarithm is $t e_i$ when $i=j$ and zero when
$i<j$. By left covariance, $f(g(t))=\exp(\chi(\log|\operatorname{diag}g(t)|))f(1)$.
Differentiation at $t=0$ proves the asserted formulas. $\square$
