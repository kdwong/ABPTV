---
id: unitary_shimura.symplectic_orthogonal_complex_action
title: Complex coordinates on the compact symplectic subgroup
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.symplectic_coordinate_rotations
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticOrthogonalComplexAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexMatrixRealification
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.UnitaryMatrixLogarithm
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactSymplecticLogarithm
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactLieStructure
  declarations:
  - Langlands.RealCoveringGroups.symplecticOrthogonalSubgroup
  - Langlands.RealCoveringGroups.symplecticOrthogonalSubgroup_eq_centralizer_symJ
  - Langlands.RealCoveringGroups.symplecticOrthogonalComplexMatrix
  - Langlands.RealCoveringGroups.symplecticCoordinateRotations_mem_orthogonal
  - Langlands.RealCoveringGroups.symplecticOrthogonalComplexMatrix_coordinateRotations
  - Langlands.RealCoveringGroups.exists_symplecticOrthogonalComplexMatrix_permutation
  - Langlands.RealCoveringGroups.symplecticOrthogonalComplexMatrix_diagonal_range
  - Langlands.RealCoveringGroups.symplecticCompactExteriorPowerRepresentation
  - Langlands.RealCoveringGroups.symplecticCompactExteriorTensorRepresentation
  - Langlands.RealCoveringGroups.symplecticOrthogonalComplexMatrix_entry
  - Langlands.RealCoveringGroups.symplecticOrthogonalComplexMatrix_injective
  - Langlands.RealCoveringGroups.symplecticOrthogonal_column_pair
  - Langlands.RealCoveringGroups.complexMatrixRealification
  - Langlands.RealCoveringGroups.complexMatrixRealification_star
  - Langlands.RealCoveringGroups.complexMatrixRealification_injective
  - Langlands.RealCoveringGroups.complexMatrixRealification_commute_J
  - Langlands.RealCoveringGroups.exists_skewHermitian_log_of_mem_unitary
  - Langlands.RealCoveringGroups.complexMatrixRealification_symplecticOrthogonalComplexMatrix
  - Langlands.RealCoveringGroups.exists_skewSymplectic_log_of_compact_matrix
  - Langlands.RealCoveringGroups.exists_symplecticOrthogonalSubgroup_lieStructure
  - Langlands.RealCoveringGroups.pathConnectedSpace_symplecticOrthogonalSubgroup
  - Langlands.RealCoveringGroups.connectedSpace_symplecticOrthogonalSubgroup_of_continuous_entries
  - Langlands.RealCoveringGroups.contMDiff_symplecticOrthogonalSubgroup_entry
verification:
  alignment: pending
---

# Complex coordinates on the compact symplectic subgroup

Let $`K`$ be the subgroup of $`\mathrm{Sp}(2n,\mathbb R)`$
consisting of orthogonal matrices for the standard Euclidean form.

**Proposition.** The identification $`(x,y)\mapsto x+iy`$ defines a
faithful complex matrix representation of $`K`$. The compact coordinate
rotations act by the phases $`\cos(t_j)+i\sin(t_j)`$ on the respective
complex coordinate lines. In particular all independent diagonal signs
occur, and the quarter rotation on one plane acts by $`i`$ on its
complex coordinate and by $`1`$ on the other coordinates. Simultaneously
permuting the two sets of real coordinates gives the corresponding
complex permutation matrix.

**Proof.** Put

$$
J=\begin{pmatrix}0&-1\\ 1&0\end{pmatrix}
$$

with the
identity matrices in the off-diagonal blocks. For $`g\in K`$,
the equations $`gJg^{\mathsf T}=J`$ and $`g^{\mathsf T}g=1`$ imply
$`gJ=Jg`$. Comparing blocks gives

$$
g=\begin{pmatrix}A&-B\\ B&A\end{pmatrix}.
$$


In the coordinates $`x+iy`$ the corresponding matrix is $`A+iB`$.
Its real and imaginary parts recover the blocks $`A`$ and $`B`$.
Multiplicativity follows from block multiplication. In the
coordinate rotations the blocks $`A,B`$ are diagonal with entries
$`\cos(t_j)`$ and $`\sin(t_j)`$. Choosing angles in $`\lbrace0,\pi\rbrace`$ gives
the independent signs. Conversely, the compact Cartan consists of
coroot signs, whose complex coordinate matrices are diagonal signs. Choosing $`\pi/2`$ on a single plane and zero
elsewhere gives the quarter-rotation formula. The real matrix with the
same permutation matrix in both diagonal blocks is symplectic and
orthogonal and has the asserted complex action. The exterior power and its
tensor square are taken for this defining complex action. $`\square`$

**Lemma.** The subgroup $`K`$ is the centralizer of $`J`$ in the
symplectic group.

**Proof.** The preceding proof gives commutation with $`J`$ for every
element of $`K`$. Conversely, if a symplectic matrix $`g`$ commutes with
$`J`$, then $`g^{\mathsf T}Jg=J`$ gives $`(g^{\mathsf T}g)J=J`$.
Since $`J^{-1}=-J`$, it follows that $`g^{\mathsf T}g=1`$. $`\square`$

**Proposition.** Let $`I`$ be a finite set. The map

$$
\mathcal R\colon M_I(\mathbb C)\longrightarrow M_{I\sqcup I}(\mathbb R),
\qquad
A+iB\longmapsto\begin{pmatrix}A&-B\\ B&A\end{pmatrix},
$$

where $`A`$ and $`B`$ are real matrices, is an injective real algebra
homomorphism. For every $`X\in M_I(\mathbb C)`$,
$`\mathcal R(X^*)=\mathcal R(X)^{\mathsf T}`$ and
$`\mathcal R(X)J=J\mathcal R(X)`$.

**Proof.** Block multiplication gives multiplicativity. The upper-left
and lower-left blocks recover $`A`$ and $`B`$, respectively. Transposing
the real block matrix gives the realification of $`A^{\mathsf T}-iB^{\mathsf T}`$.
Multiplication by $`J`$ on either side gives the block matrix with rows
$`(-B,-A)`$ and $`(A,-B)`$. $`\square`$

**Proposition.** Every finite complex unitary matrix $`U`$ admits a
logarithm $`L`$ satisfying $`L^*=-L`$ and $`\exp L=U`$.

**Proof.** The unitary matrix $`U`$ is normal and its spectrum is a finite
subset of the unit circle. The function $`f(z)=i\arg z`$ is continuous on
this finite spectrum. Its conjugate is $`-f`$, and $`\exp(f(z))=z`$ on the
spectrum. Thus the continuous functional calculus gives $`L=f(U)`$ with
$`L^*=-L`$ and $`\exp L=U`$. $`\square`$

**Proposition.** For every $`g\in K`$, realification of the complex
coordinate matrix $`U`$ of $`g`$ recovers $`g`$. There exists
$`Z\in\mathfrak{sp}(\mathbb R^I\oplus\mathbb R^I)`$ with
$`Z^{\mathsf T}=-Z`$ and $`\exp Z=g`$.

**Proof.** The blocks of $`g`$ give $`\mathcal R(U)=g`$ by the first
proposition. Thus $`\mathcal R(U^*U)=g^{\mathsf T}g=1`$, so injectivity
of $`\mathcal R`$ gives $`U^*U=1`$. Choose a skew-Hermitian logarithm $`L`$
of $`U`$ by the preceding proposition and set $`Z=\mathcal R(L)`$.
Then $`Z^{\mathsf T}=-Z`$ and $`ZJ=JZ`$. Hence $`Z^{\mathsf T}J+JZ=0`$,
which is the defining relation of the symplectic Lie algebra.
The exponential series commutes with the continuous algebra
homomorphism $`\mathcal R`$, so $`\exp Z=\mathcal R(U)=g`$. $`\square`$

**Proposition.** The compact symplectic subgroup $`K`$, with its
matrix topology, admits a real Lie group structure. It is path
connected, and the real entries of its defining matrices are smooth.

**Proof.** Let $`s`$ be the real point corresponding to $`J`$ under the
real-point identification for the standard symplectic group scheme.
The square of algebraic conjugation by $`s`$ acts as the identity on
real points, since $`J^2=-1`$. On a smooth geometrically connected affine
real group, real points determine the pullback of each regular
function. Thus conjugation by $`s`$ is an algebraic involution. Its
real fixed subgroup is identified with the centralizer of $`J`$, which
is $`K`$. Transport the Lie charts of the real fixed subgroup through
the group homeomorphism. The inclusion of $`K`$ into the invertible
matrices is continuous, since inversion on $`K`$ is transposition.
It is therefore a smooth homomorphism, and its matrix entries are
smooth by linearity of entry evaluation.

For each $`g\in K`$, let $`Z`$ be its skew-symmetric symplectic logarithm.
For every real $`t`$, the matrix $`\exp(tZ)`$ is symplectic and satisfies

$$
\exp(tZ)^{\mathsf T}\exp(tZ)=\exp(-tZ)\exp(tZ)=1.
$$

The restriction of this curve to the unit interval joins the identity
to $`g`$ in $`K`$. $`\square`$


**Corollary.** Let $`K=\mathrm{Sp}(2n,\mathbb R)\cap\mathrm{O}(2n)`$ carry a compact topology for which all real matrix-entry functions are continuous. Then $`K`$ is connected.

**Proof.** The matrix inclusion is continuous and injective into the Hausdorff real matrix space. Compactness therefore makes it an embedding. Its image is the same subset as for the usual matrix topology and is connected by the preceding path-connectedness theorem. An embedding reflects connectedness of its image, so $`K`$ is connected. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/symplectic_orthogonal_complex_action.md) includes supplementary proofs for this entry.
