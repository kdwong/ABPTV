---
id: unitary_shimura.type_a_compact_lie_algebra
title: The compact orthogonal Lie algebra in type A
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_compact_plane_rotation
- unitary_shimura.highest_weight_spectral_comparison
- unitary_shimura.adjoint_differential_spectra
- unitary_shimura.periodic_simultaneous_weights
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactRankTwo
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactLieAlgebra
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneSpectrum
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAIsotropicRotationComparison
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutivePairing
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations
  declarations:
  - Langlands.RealCoveringGroups.exists_typeA_compactMatrixLieDifferential
  - Langlands.RealCoveringGroups.typeA_compactMatrixLieDifferential_plane
  - Langlands.RealCoveringGroups.typeA_compactMatrixLieDifferential_skew
  - Langlands.RealCoveringGroups.skewSingle_mem_of_consecutive
  - Langlands.RealCoveringGroups.exists_typeA_compactLieEquiv_so
  - Langlands.RealCoveringGroups.exists_complexification_orthogonal_so_equiv
  - Langlands.RealCoveringGroups.exists_complexification_orthogonal_so_equiv_of_lieEquiv
  - Langlands.RealCoveringGroups.exists_typeA_complexificationEquiv_so
  - Langlands.RealCoveringGroups.exists_typeACompactPlaneRotation_conjugate
  - Langlands.RealCoveringGroups.typeA_definingRotation_apply_of_imaginaryMatrixEigenvector
  - Langlands.RealCoveringGroups.definingRotation_apply_of_imaginaryMatrixEigenvector
  - Langlands.RealCoveringGroups.typeAConsecutivePairIndex
  - Langlands.RealCoveringGroups.exists_typeAEvenPairingEquiv
  - Langlands.RealCoveringGroups.exists_typeAOddPairingEquiv
  - Langlands.RealCoveringGroups.exists_typeA_planeIndexEquiv
  - Langlands.RealCoveringGroups.exists_specialOrthogonalCayleyComplexLieEquiv_so_with_matrix
  - Langlands.RealCoveringGroups.exists_specialOrthogonalCayleyPairedRotations
  - Langlands.RealCoveringGroups.exists_specialOrthogonalCayleyPairedRotations_with_matrix
verification:
  alignment: pending
---

# The compact orthogonal Lie algebra in type A

Let $`K`$ be the special orthogonal subgroup of the real special linear
matrix group on $`n+1`$ coordinates, with a real Lie group structure in
which the matrix entries and the consecutive coordinate-plane rotations
are smooth. Write $`E_{ij}`$ for the matrix unit in row $`i`$ and column $`j`$.

**Proposition.** The differential of the matrix inclusion identifies the
Lie algebra of $`K`$ with the real skew-symmetric matrices. The tangent of
the rotation in the consecutive coordinates $`i,i+1`$ maps to
$`E_{i,i+1}-E_{i+1,i}`$. Scalar extension identifies the complexified compact
Lie algebra with the complex skew-symmetric matrices.

**Proof.** The matrix inclusion is faithful, so its differential is
injective. On an exponential curve through the identity, inversion
reverses the parameter and transposes the matrix. Differentiation shows
that the image is skew-symmetric. The derivative of a consecutive plane
rotation at zero is $`E_{i,i+1}-E_{i+1,i}`$. For distinct $`i,j,k`$ the bracket
of $`E_{ij}-E_{ji}`$ with $`E_{jk}-E_{kj}`$ is $`E_{ik}-E_{ki}`$. Induction on
the distance between indices therefore supplies every elementary skew
matrix, and these span the real skew-symmetric matrices.

Write a complex skew-symmetric matrix as $`A+iB`$ with $`A,B`$ real. Both
$`A`$ and $`B`$ are skew-symmetric, which proves surjectivity of the natural
scalar extension. The uniqueness of the real and imaginary parts proves
injectivity. The matrix commutator is compatible with scalar extension,
so the resulting linear isomorphism is a Lie algebra isomorphism. $`\square`$

**Proposition.** Let $`Y`$ and $`Z`$ be the tangent vectors of two standard
coordinate-plane rotations in $`K`$. For every smooth finite-dimensional
complex representation $`\rho`$ of $`K`$ and every $`c\in\mathbb R`$, the
eigenvalues of $`i\thinspace d\rho(Y)`$ have absolute value at most $`c`$ if and only
if the eigenvalues of $`i\thinspace d\rho(Z)`$ have absolute value at most $`c`$.

**Proof.** A permutation taking the ordered pair of coordinates of $`Y`$
to that of $`Z`$ has a determinant-one signed permutation representative
in $`K`$. Its conjugation takes the skew matrix of $`Y`$ to the skew matrix
of $`Z`$ up to a sign, namely the product of the two column signs. The
matrix differential is faithful and intertwines the adjoint action,
so $`\mathrm{Ad}(g)Y=\pm Z`$ for such a representative $`g`$.
The representation operator $`\rho(g)`$ intertwines $`i\thinspace d\rho(Y)`$
and $`\pm i\thinspace d\rho(Z)`$. Changing the sign of an eigenvalue preserves its
absolute value. $`\square`$

**Corollary.** Let $`(\gamma_j)_{j\in J}`$ be the standard rotations in
pairwise disjoint coordinate planes, and let $`Z_j=\gamma_j'(0)`$. Suppose
the $`\gamma_j`$ are smooth and that $`i\thinspace d\rho(Y)`$ has eigenvalues of absolute
value at most two for the tangent $`Y`$ of one standard coordinate-plane
rotation. Then $`V`$ is the direct sum of the joint eigenspaces of the
$`i\thinspace d\rho(Z_j)`$ indexed by $`\lbrace-2,-1,0,1,2\rbrace^{J}`$.

**Proof.** The rotations commute because their planes are pairwise
disjoint, and they have period $`2\pi`$. The preceding proposition gives
the bound two for each $`i\thinspace d\rho(Z_j)`$. The simultaneous weight
decomposition for commuting periodic rotations gives the assertion.
$`\square`$

**Proposition.** Let $`D=E_{p,q}-E_{q,p}`$ be the matrix derivative
of a standard coordinate rotation $`R(t)`$ in the defining
representation. If $`iDv=mv`$ for $`v\in\mathbb C^{n+1}`$ and
$`m\in\mathbb C`$, then $`R(t)v=e^{-imt}v`$ for every $`t\in\mathbb R`$.

**Proof.** The one-parameter group law gives
$`\frac{d}{dt}R(t)v=R(t)Dv=-imR(t)v`$. Multiplying by $`e^{imt}`$
gives a differentiable function with zero derivative and value $`v`$
at zero. $`\square`$

The consecutive planes $`(2i,2i+1)`$, for
$`0\le i<\lfloor(n+1)/2\rfloor`$, partition the coordinate set when
$`n+1`$ is even. When $`n+1`$ is odd, these planes leave just the final
coordinate. Division with remainder by $`2`$ gives the inverse
coordinate bijections in both cases.

**Corollary.** For the Cayley atlas of the real special orthogonal
group, the complexified tangent Lie algebra is isomorphic to the
complex skew-symmetric matrices. If $`X`$ is a tangent vector in the Cayley chart,
the comparison sends $`z\otimes X`$ to the complex matrix $`2zX`$.
If $`Z_{pq}`$ is the velocity of the
coordinate-plane rotation on the ordered pair $`(p,q)`$, the isomorphism
sends $`i\otimes Z_{pq}`$ to $`i(E_{pq}-E_{qp})`$.

**Proof.** The isomorphism is the scalar extension of the real
matrix differential followed by entrywise complexification. The
real differential takes $`Z_{pq}`$ to $`E_{pq}-E_{qp}`$ by differentiation
of the rotation block. The formula on simple tensors gives the
conclusion. $`\square`$

**Corollary.** Let $`R_i(t)`$ be the standard rotation in the ordered
plane $`(q_i,p_i)`$, and let $`Z_i=R_i'(0)`$. Suppose an isomorphism of
the complex skew-symmetric Lie algebra with the Lie algebra of a
paired form sends $`i(E_{q_i p_i}-E_{p_i q_i})`$ to the paired diagonal
operator $`D_i=E_{p_i p_i}-E_{q_i q_i}`$. Suppose a basis $`(b_x)`$
diagonalizes the preimages of the $`D_i`$, with respective eigenvalues
$`m_i(x)=1_{\lbrace p_i\rbrace}(x)-1_{\lbrace q_i\rbrace}(x)`$. Then the composition of the
Cayley identification with this isomorphism sends $`i\otimes Z_i`$
to $`D_i`$, and

$$
R_i(t)b_x=e^{-it m_i(x)}b_x.
$$

**Proof.** The formula for $`i\otimes Z_i`$ follows from the preceding
corollary. The defining matrix action is smooth, so the exponential
formula follows from the one-parameter rotation proposition applied
to $`b_x`$. $`\square`$

**Proposition.** For any two ordered coordinate planes in the same
real Euclidean space, their full rotation curves are conjugate under
the special orthogonal group up to reversal of the parameter.

**Proof.** Extend the bijection between the two ordered pairs of
coordinate axes to a permutation and take a determinant-one signed
permutation representative. The diagonal projection onto the first
plane is carried to the diagonal projection onto the second plane.
The elementary skew matrix of the first plane is carried to that
of the second multiplied by the product of the signs on the two
axes. In the rotation matrix the former has coefficient $`\cos t-1`$
and the latter coefficient $`\sin t`$. Hence the representative
conjugates the rotations with the same or the reversed parameter,
according to the product of the signs. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/type_a_compact_lie_algebra.md) includes supplementary proofs for this entry.
