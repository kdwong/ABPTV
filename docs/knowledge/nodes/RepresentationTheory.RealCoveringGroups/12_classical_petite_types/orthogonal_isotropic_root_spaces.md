---
id: unitary_shimura.orthogonal_isotropic_root_spaces
title: Orthogonal root spaces in isotropic coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_compact_lie_algebra
- unitary_shimura.highest_weight_lowering
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicRootSpaces
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicHighestWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicSl2
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicCoordinates
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalPairedPlaneCoordinates
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicReindex
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactHighestWeight
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorHighestWeights
  declarations:
  - Langlands.RealCoveringGroups.orthogonalPairingMatrix
  - Langlands.RealCoveringGroups.mem_orthogonalPairingLieAlgebra_iff
  - Langlands.RealCoveringGroups.orthogonalPairingRootVector
  - Langlands.RealCoveringGroups.orthogonalPairingDiagonal
  - Langlands.RealCoveringGroups.lie_orthogonalPairingDiagonal_rootVector
  - Langlands.RealCoveringGroups.orthogonalPairing_eq_sum_rootVectors
  - Langlands.RealCoveringGroups.orthogonalPairing_positive_eigenspace_le_ker
  - Langlands.RealCoveringGroups.orthogonalPairingDiagonal_eq_sum_coordinates
  - Langlands.RealCoveringGroups.orthogonalPairingNegative
  - Langlands.RealCoveringGroups.orthogonalPairingBorel
  - Langlands.RealCoveringGroups.orthogonalPairingNegative_sup_borel
  - Langlands.RealCoveringGroups.orthogonalPairingNegative_le_iSup_eigenspace
  - Langlands.RealCoveringGroups.orthogonalPairingBorel_sub_diagonal_le_iSup_eigenspace
  - Langlands.RealCoveringGroups.exists_maximal_real_eigenvector_of_lie
  - Langlands.RealCoveringGroups.exists_maximal_real_jointEigenvector_of_iSup_eq_top
  - Langlands.RealCoveringGroups.lie_eq_zero_of_positive_eigenspace_of_maximal
  - Langlands.RealCoveringGroups.orthogonalPairingRootVector_lie_eq_zero_of_maximal
  - Langlands.RealCoveringGroups.orthogonalPairingBorel_eigenvector_of_maximal
  - Langlands.RealCoveringGroups.exists_orthogonalLieModuleEquiv_of_same_highestWeight
  - Langlands.RealCoveringGroups.exists_orthogonalCompactIntertwiner_of_highestWeight_line
  - Langlands.RealCoveringGroups.isSimpleModule_span_of_complexified_weight_line
  - Langlands.RealCoveringGroups.isIrreducible_orthogonal_differential
  - Langlands.RealCoveringGroups.isSl2Triple_orthogonalPairing_long
  - Langlands.RealCoveringGroups.isSl2Triple_orthogonalPairing_short
  - Langlands.RealCoveringGroups.orthogonalPairing_weight_le_of_long_root
  - Langlands.RealCoveringGroups.orthogonalPairing_weight_nonneg_of_short_root
  - Langlands.RealCoveringGroups.orthogonalPairingRootVector_opposite_diagonal
  - Langlands.RealCoveringGroups.orthogonalPairing_abs_weight_le_of_long_roots
  - Langlands.RealCoveringGroups.orthogonalPairing_dominance_of_maximal
  - Langlands.RealCoveringGroups.orthogonalEvenOpposite
  - Langlands.RealCoveringGroups.orthogonalEvenOpposite_involutive
  - Langlands.RealCoveringGroups.orthogonalOddOpposite
  - Langlands.RealCoveringGroups.orthogonalOddOpposite_involutive
  - Langlands.RealCoveringGroups.orthogonalIsotropicChange
  - Langlands.RealCoveringGroups.orthogonalEvenPlane
  - Langlands.RealCoveringGroups.orthogonalOppositeDiagonal
  - Langlands.RealCoveringGroups.orthogonalEvenPlane_single
  - Langlands.RealCoveringGroups.exists_orthogonalIsotropicEvenBasis
  - Langlands.RealCoveringGroups.exists_orthogonalIsotropicOddBasis
  - Langlands.RealCoveringGroups.exists_orthogonalIsotropicOddLieEquiv
  - Langlands.RealCoveringGroups.exists_orthogonalEvenPairedPlaneCoordinates
  - Langlands.RealCoveringGroups.exists_orthogonalEvenPairedPlaneCoordinates_with_matrix
  - Langlands.RealCoveringGroups.exists_orthogonalOddPairedPlaneCoordinates
  - Langlands.RealCoveringGroups.exists_orthogonalIsotropicLieEquiv_reindex
  - Langlands.RealCoveringGroups.orthogonalIsotropic_reindex_skew_apply
  - Langlands.RealCoveringGroups.exists_orthogonalPairedPlanes_reindex
  - Langlands.RealCoveringGroups.lie_eq_sum_smul_of_jointEigenvector
verification:
  alignment: pending
---

# Orthogonal root spaces in isotropic coordinates

Let $`J`$ be a finite set equipped with an involution $`j\mapsto j^*`$.
For matrices over $`\mathbb C`$ indexed by $`J`$, let $`E_{ij}`$ be a matrix
unit and let $`Q_{ij}`$ equal $`1`$ when $`i^*=j`$ and $`0`$ otherwise.
Write $`\mathfrak l=\lbrace X:X^{\mathsf T}Q=-QX\rbrace`$ for the Lie algebra of
endomorphisms skew-adjoint with respect to the form $`Q`$.

**Proposition.** For all $`i,j\in J`$, put $`R_{ij}=E_{ij}-E_{j^*,i^*}`$.
Every $`R_{ij}`$ belongs to $`\mathfrak l`$, and

$$
X=\tfrac12\sum_{i,j}X_{ij}R_{ij}\qquad(X\in\mathfrak l).
$$

If $`h\colon J\to\mathbb R`$ satisfies $`h_{i^*}=-h_i`$, then
$`H=\mathrm{diag}(h)`$ belongs to $`\mathfrak l`$ and
$`[H,R_{ij}]=(h_i-h_j)R_{ij}`$.

The matrices supported on the positions $`h_i<h_j`$ form a Lie
subalgebra of $`\mathfrak l`$. It is contained in the sum of the
negative eigenspaces of $`\mathrm{ad}(H)`$ and is complementary
to the subalgebra supported on the positions $`h_i\ge h_j`$. If the
$`h_i`$ are distinct, subtracting the diagonal from an element of the
latter subalgebra gives a vector in the sum of the positive
eigenspaces of $`\mathrm{ad}(H)`$.

**Proof.** The defining equation is equivalent entrywise to
$`X_{j^*,i^*}=-X_{ij}`$. This gives the inclusion of the $`R_{ij}`$ and
the formula expressing $`X`$ as their linear combination by evaluating
both sides at each entry. The same equation gives the diagonal
assertion. Left and right multiplication by $`H`$ multiply the
$`(i,j)`$ entry by $`h_i`$ and $`h_j`$, respectively.

The relations $`h_i<h_j`$ and $`h_i\ge h_j`$ are each transitive, so the
corresponding support conditions are preserved by matrix multiplication
and hence by brackets. The interchange $`(i,j)\mapsto(j^*,i^*)`$
preserves both conditions. Thus retaining the entries of either
support gives a skew-adjoint endomorphism, and the two resulting
parts sum to the given matrix. In the expansion in $`R_{ij}`$, every
nonzero coefficient in the strictly negative part has $`h_i-h_j<0`$.
For an element of the nonnegative part with its diagonal removed,
a nonzero coefficient has $`h_i-h_j>0`$ when the $`h_i`$ are distinct.
$`\square`$

**Proposition.** Let $`H`$ be a real diagonal as above. In a nonzero
finite-dimensional complex $`\mathfrak l`$-module, choose an eigenvector
of $`H`$ whose eigenvalue has maximal real part. Every positive adjoint
eigenspace of $`H`$ annihilates that vector. Suppose the entries of $`H`$
are distinct. Two irreducible $`\mathfrak l`$-modules are isomorphic if
each has a nonzero vector annihilated by the positive adjoint
eigenspaces of $`H`$ and both vectors have the same character for every
diagonal in $`\mathfrak l`$.

**Proof.** The spectrum of $`H`$ on a nonzero finite-dimensional complex
module is finite and nonempty. If $`Hv=zv`$ and $`[H,X]=\alpha X`$, then
$`H(Xv)=(z+\alpha)Xv`$. When $`\mathrm{Re}(\alpha)>0`$, maximality
forces $`Xv=0`$. If the module is spanned by simultaneous eigenspaces
of diagonal directions whose linear combination is $`H`$, the
maximal eigenvalue occurs on at least one nonzero simultaneous
eigenspace. Otherwise the other eigenspaces of $`H`$ span the module,
contradicting their independence from the maximal eigenspace.
For the isomorphism assertion, the preceding
decomposition shows that the nonnegative subalgebra acts by the same
scalar on the two distinguished lines. The negative subalgebra is
spanned by adjoint eigenvectors with negative real eigenvalues.
The uniqueness theorem for generation by the negative subalgebra
therefore gives an isomorphism taking the first distinguished vector
to the second. $`\square`$

**Proposition.** If $`i,j`$ are distinct nonfixed coordinates and
$`i^*\ne j`$, then $`(R_{ii}-R_{jj},R_{ij},R_{ji})`$ is an
$`\mathfrak{sl}_2`$-triple. If $`i\ne i^*`$, $`j=j^*`$, and $`i\ne j`$, then
$`(2R_{ii},R_{ij},2R_{ji})`$ is an $`\mathfrak{sl}_2`$-triple. In a
finite-dimensional module, let a nonzero vector annihilated by $`R_{ij}`$
have integral weights $`m,n`$ for $`R_{ii},R_{jj}`$, respectively. The long
root gives $`m\ge n`$ and the short root gives $`m\ge0`$. If the vector in
the long-root case is also annihilated by $`R_{i,j^*}`$, then $`m\ge |n|`$.

**Proof.** In the long-root case matrix multiplication gives
$`[R_{ij},R_{ji}]=R_{ii}-R_{jj}`$. In the short-root case it gives
$`[R_{ij},R_{ji}]=R_{ii}`$, since the contributions at the fixed coordinate
$`j`$ cancel. The diagonal bracket formula gives the other two relations
in each triple. The finite-dimensional $`\mathfrak{sl}_2`$ theorem says
that the eigenvalue of the diagonal member of a triple on a nonzero
vector killed by its raising member is a nonnegative integer.
These eigenvalues are $`m-n`$ and $`2m`$, respectively. The identity
$`R_{j^*,j^*}=-R_{jj}`$ gives the inequality $`m\ge -n`$ by applying the
long-root assertion to $`i,j^*`$. $`\square`$

**Corollary.** Choose one coordinate from each isotropic pair, ordered
so that the corresponding $`h_i`$ are positive and strictly decreasing.
Let $`m_i`$ be the integral weights of a simultaneous diagonal eigenvector
whose $`H`$-eigenvalue has maximal real part. Then $`m_i\ge |m_j|`$ for $`i<j`$.
If there is a fixed coordinate for the involution, then $`m_i\ge0`$ for
every $`i`$.

**Proof.** For $`i<j`$, both $`R_{ij}`$ and $`R_{i,j^*}`$ have strictly
positive adjoint eigenvalue, so they annihilate the vector. A fixed
coordinate has $`h_j=0`$, so the short raising direction from that
coordinate to $`i`$ also annihilates the vector. The preceding proposition
gives both conclusions. $`\square`$

**Proposition.** Let $`(e_i,e'_i)`$ be disjoint pairs in the standard
orthonormal basis for the complex symmetric bilinear form. In odd
dimension retain the remaining coordinate. Replacing each pair by
$`e_i+i e'_i`$ and $`(e_i-i e'_i)/2`$ identifies the skew-symmetric matrix
Lie algebra with the paired orthogonal Lie algebra above. For any
coefficients $`s_i\in\mathbb C`$, the operator
$`i\sum_i s_i(E_{i,i'}-E_{i',i})`$ is diagonal in this basis with
entries $`-s_i,s_i`$ on the two new vectors and zero on the retained
coordinate.

**Proof.** In each pair let $`P`$ have the two new vectors as its
columns. Then $`P^{\mathsf T}P`$ exchanges the two coordinates, and
conjugation by $`P`$ identifies the Lie algebra of the identity form
with the Lie algebra of the paired form. Acting on the two columns
by the displayed operator multiplies them by $`-s_i`$ and $`s_i`$,
respectively. The change of basis is the identity on the retained
coordinate. $`\square`$

In particular, for the even comparison $`F`$ and its change of basis $`P`$,
one has $`XP=PF(X)`$ for every complex skew-symmetric matrix $`X`$.
In the even and odd cases the same change of basis gives both the
isomorphism of Lie algebras and the simultaneous diagonalization in
the defining representation. A bijection $`e`$ on the coordinate
labels transports the paired form by the involution $`e\circ *\circ e^{-1}`$.
The corresponding permutation of the defining basis conjugates the
elementary skew matrix for $`(p,q)`$ to that for $`(e(p),e(q))`$. Thus
the Lie algebra comparison and the coordinates of its defining
representation are transported by the same bijection.

**Corollary.** Let $`v`$ be a simultaneous eigenvector for the paired diagonal
algebra, and suppose its eigenvalue under the real height diagonal has
maximal real part. Then every element of the associated Borel subalgebra
acts on $`v`$ by a scalar.

**Proof.** Subtracting the diagonal part of an element of the Borel leaves
a sum of positive adjoint eigenvectors. These annihilate $`v`$ by maximality.
The diagonal part acts by a scalar. $`\square`$

**Proposition.** Let $`U`$ be a smooth finite-dimensional complex representation
of a compact Lie group $`K`$. Suppose that the common eigenspace of a family
of operators from the complexified differentiated action is the line
$`\mathbb C u`$, with $`u\ne 0`$. Then the linear span of the $`K`$-orbit of $`u`$
is irreducible.

**Proof.** Complete reducibility gives an irreducible subrepresentation
$`S`$ of the orbit span and a $`K`$-equivariant projection onto $`S`$. The
projection of $`u`$ is nonzero, since otherwise the projection would
annihilate the orbit span and hence $`S`$. It commutes with the differentiated
action, so it maps $`u`$ to a nonzero multiple of $`u`$. Thus $`u`$ belongs to
$`S`$ and generates $`S`$. $`\square`$

**Proposition.** For a connected compact Lie group, a smooth finite-dimensional
irreducible complex representation remains irreducible under its
complexified differential transported by a Lie algebra isomorphism.

**Proof.** A subspace invariant under the transported action is invariant
under the real differential. It is therefore invariant under exponentials
and hence under the connected group. $`\square`$

**Proposition.** Let $`K`$ be a connected compact Lie group whose
complexified Lie algebra is identified with $`\mathfrak l`$. Let
$`V`$ and $`U`$ be smooth finite-dimensional complex representations
of $`K`$, with $`V`$ irreducible. Suppose that $`v\in V`$ and $`u\in U`$
are nonzero vectors with the same diagonal character, both
annihilated by the positive root spaces. If the associated
diagonal weight space in $`U`$ is one-dimensional, there is an
injective $`K`$-homomorphism $`V\to U`$ carrying $`v`$ to $`u`$.

**Proof.** The span of the $`K`$-orbit of $`u`$ contains an irreducible
summand $`S`$. By complete reducibility there is a $`K`$-equivariant
projection of $`U`$ onto $`S`$. Its value at $`u`$ is nonzero since a
projection that kills $`u`$ kills its orbit span. It commutes with
the complexified differential and hence preserves the diagonal
weight line of $`u`$. Its value at $`u`$ is therefore a nonzero
scalar multiple of $`u`$, so $`u\in S`$. The highest-weight
comparison identifies $`V`$ with $`S`$ as Lie algebra modules and
carries $`v`$ to $`u`$. Connectedness implies that this isomorphism
is $`K`$-equivariant. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/orthogonal_isotropic_root_spaces.md) includes supplementary proofs for this entry.
