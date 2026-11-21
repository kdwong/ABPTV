---
id: unitary_shimura.type_a_matrix_cartan_involution
title: The Cartan involution and the split logarithm in type A
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_matrix_diagonal_cartan
- unitary_shimura.type_a_upper_triangular_log_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCartanInvolution
  declarations:
  - Langlands.RealCoveringGroups.typeAMatrixNegativeTranspose
  - Langlands.RealCoveringGroups.typeAMatrixCartanInvolution
  - Langlands.RealCoveringGroups.typeAMatrixCartanInvolution_involutive
  - Langlands.RealCoveringGroups.typeAMatrixCartanInvolution_diagonal
  - Langlands.RealCoveringGroups.typeAMatrixDiagonalCoordinates_comap
  - Langlands.RealCoveringGroups.mfderiv_typeAUpperTriangularLog_cartan
verification:
  alignment: pending
---

# The Cartan involution and the split logarithm in type A

**Proposition.** For a finite coordinate set $J$, the map
$X\mapsto-X^{\mathsf T}$ is an involutive Lie automorphism of
$\mathfrak{gl}(\mathbb R^J)$. Under a Lie isomorphism
$D:\mathfrak g\to\mathfrak{gl}(\mathbb R^J)$, it induces an
involution on $\mathfrak g$ that is minus the identity on the
inverse image $\mathfrak a$ of the diagonal subalgebra. The diagonal
coordinates of $D$ give a linear isomorphism
$c:\mathfrak a\to\mathbb R^J$.

**Proof.** Transposition reverses the order of matrix multiplication,
so negative transpose preserves the commutator. A second application
is the identity, and transposition fixes diagonal matrices. The
restriction of $D$ identifies $\mathfrak a$ with the diagonal
subalgebra, on which taking the diagonal coordinates has inverse
given by forming a diagonal matrix. $\square$

**Corollary.** Let $B\hookrightarrow G$ be the original upper triangular
inclusion, let $\ell$ be its split logarithm, and use the units Lie
equivalence for $D:T_1G\to\mathfrak{gl}(\mathbb R^J)$. If
$Y\in T_1B$ has inclusion differential $X\in\mathfrak a$,
then $d\ell_1(Y)=c(X)$.

**Proof.** Each coordinate of $d\ell_1(Y)$ is the corresponding
diagonal entry of $D(X)$. These are exactly the coordinates
defining $c$. $\square$
