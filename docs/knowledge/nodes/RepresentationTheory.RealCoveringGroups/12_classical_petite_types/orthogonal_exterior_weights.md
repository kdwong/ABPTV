---
id: unitary_shimura.orthogonal_exterior_weights
title: Highest weights in orthogonal exterior tensors
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_isotropic_root_spaces
- unitary_shimura.exterior_tensor_rotation_level
- unitary_shimura.exterior_tensor_compact_orbit
- unitary_shimura.type_a_compact_lie_algebra
- unitary_shimura.exterior_tensor_orbit_spherical
- unitary_shimura.type_a_compact_plane_rotation
- unitary_shimura.periodic_simultaneous_weights
- unitary_shimura.orthogonal_rank_one_rotations
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 12.1, p. 731
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorHighestWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorCompactRealization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorOneColumn
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCayleyExteriorPower
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCayleyReferencePlane
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductExteriorReduction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactExteriorDegrees
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAExteriorHighestWeightOrbits
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyHighestWeightOrbits
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPrescribedExteriorCompactTypes
  declarations:
  - Langlands.RealCoveringGroups.orthogonalExteriorPairWeight
  - Langlands.RealCoveringGroups.existsUnique_orthogonalExteriorPairWeight
  - Langlands.RealCoveringGroups.existsUnique_orthogonalExteriorPairWeight_signed
  - Langlands.RealCoveringGroups.exists_orthogonalExteriorPairWeight_line
  - Langlands.RealCoveringGroups.orthogonalExteriorPairWeight_ne_of_positive_shift
  - Langlands.RealCoveringGroups.exists_orthogonalExterior_highestWeight_line
  - Langlands.RealCoveringGroups.imaginaryDifferential_matrixExteriorTensorOfDegrees_apply_pairedBasis
  - Langlands.RealCoveringGroups.exists_orthogonalCompactIntertwiner_to_exteriorTensor
  - Langlands.RealCoveringGroups.exists_orthogonalCompactIntertwiner_to_exteriorTensor_of_bound
  - Langlands.RealCoveringGroups.matrixExteriorPowerRepresentation_degreeZero_eq_one
  - Langlands.RealCoveringGroups.matrixExteriorTensor_rightDegreeZeroEquiv
  - Langlands.RealCoveringGroups.exists_orthogonalCompactIntertwiner_to_exteriorPower_of_bound
  - Langlands.RealCoveringGroups.exists_specialOrthogonalCayleyIntertwiner_to_exteriorPower_of_bound
  - Langlands.RealCoveringGroups.exists_specialOrthogonalCayleyIntertwiner_to_exteriorPower_of_reference_bound
  - Langlands.RealCoveringGroups.exists_orthogonalProductExteriorReduction_of_referenceRotationBounds
  - Langlands.RealCoveringGroups.exists_coordinatePairWedge_of_equal_exterior_degrees
  - Langlands.RealCoveringGroups.exists_coordinatePairWedge_of_equal_exterior_degrees_with_support
  - Langlands.RealCoveringGroups.exists_typeAExteriorOrbit_highestWeight
  - Langlands.RealCoveringGroups.typeAExteriorHighestWeight
  - Langlands.RealCoveringGroups.typeAExteriorHighestWeight_properties
  - Langlands.RealCoveringGroups.exists_typeAExteriorOrbit_prescribedHighestWeight
  - Langlands.RealCoveringGroups.exists_typeAExteriorOrbit_isotropicPairs_prescribedHighestWeight
  - Langlands.RealCoveringGroups.exists_typeAExteriorOrbit_isotropicPairs_prescribedHighestWeight_with_support
  - Langlands.RealCoveringGroups.exists_specialOrthogonalCayleyExteriorOrbit_prescribedHighestWeight
  - Langlands.RealCoveringGroups.exists_specialOrthogonalCayleyExteriorOrbit_prescribedHighestWeight_with_support
  - Langlands.RealCoveringGroups.exists_specialOrthogonalCayleyExteriorOrbit_prescribedHighestWeight_with_matrix
  - Langlands.RealCoveringGroups.exists_typeA_consecutivePairing_height_comparison
  - Langlands.RealCoveringGroups.exists_typeA_prescribedExteriorCompactType
  - Langlands.RealCoveringGroups.exists_typeA_prescribedExteriorCompactType_normalized
verification:
  alignment: pending
---

# Highest weights in orthogonal exterior tensors

Let $J$ be a finite ordered coordinate set, let $x\mapsto x^*$ be an
involution of $J$, and choose one coordinate $p_i$ in each two-element
orbit, indexed by a finite set $I$. Put $q_i=p_i^*$. In the tensor
product of the exterior powers of degrees $r$ and $s$, write $b_{S,T}$
for the basis tensor of the wedges indexed by $S,T\subseteq J$. Its
weight on the diagonal direction $E_{p_i,p_i}-E_{q_i,q_i}$ is
$$
w_i(S,T)=1_S(p_i)-1_S(q_i)+1_T(p_i)-1_T(q_i).
$$

For the standard coordinates numbered from zero, put
$l=\lfloor |J|/2\rfloor$, $q_i=2i$, and $p_i=2i+1$ for $0\leq i<l$.
The heights $h(p_i)=l-i$ and $h(q_i)=-(l-i)$ are distinct, and are
extended by height zero at the last coordinate when $|J|$ is odd.
Thus $h$ is injective, $h(x^*)=-h(x)$, and the positive heights are
strictly decreasing in the index $i$.

**Proposition.** Let $m\in\mathbb Z^I$ satisfy $|m_i|\le2$. Put
$r=\#\{i:m_i\ne0\}$ and $s=\#\{i:|m_i|=2\}$. There is exactly one
pair $(S,T)$ of the specified cardinalities with $w(S,T)=m$.
The corresponding simultaneous weight space is the line
$\mathbb C b_{S,T}$.

**Proof.** Orient each pair so that the required weight is nonnegative.
A coordinate of weight $2$ requires both subsets to contain the
positive coordinate and omit the negative one. This determines the
smaller subset, since it has cardinality $s$. Each remaining nonzero
coordinate then has weight $1$ and forces the corresponding positive
coordinate into the larger subset. This accounts for all $r$ elements
of the larger subset. The resulting pair has the prescribed weight.
Every simultaneous weight space is spanned by its basis tensors,
which proves the last assertion. $\square$

**Proposition.** Suppose $d\in\mathbb Z^I$ satisfies $d_i=1$
for some $i$, and $|m_j|\le m_i$ whenever $d_j\ne0$.
Then $m+d$ does not occur as a weight in these two exterior degrees.

**Proof.** Every basis weight $w$ satisfies
$$
|w_j|\le2,\qquad
\#\{j:|w_j|=2\}\le s,\qquad
\sum_j|w_j|\le r+s.
$$
A coordinate of absolute weight two uses an element of each subset.
The total absolute weight is bounded by the total number of selected
coordinates in the two subsets. If $m_i=2$, the first bound is
violated. If $m_i=1$, every coordinate of absolute weight two is
unchanged and the coordinate $i$ acquires weight two, so the second
bound is violated. If $m_i=0$, all nonzero coordinates are unchanged
and the sum of absolute weights increases from $r+s$, contrary to
the third bound. $\square$

**Proposition.** Let $h\colon J\to\mathbb R$ be injective with
$h(x^*)=-h(x)$ and $h(p_i)>0$. Suppose $m_i\ge |m_j|$ whenever
$h(p_i)>h(p_j)$, and $m_i\ge0$ for all $i$ if the involution has
a fixed point. For any action of the paired orthogonal Lie algebra
whose diagonal operators act by the displayed weights, the weight
line of $m$ is annihilated by the positive root spaces for
$\operatorname{diag}(h)$.

**Proof.** A positive paired matrix unit is
$R_{xy}=E_{xy}-E_{y^*,x^*}$ with $h(x)>h(y)$. It is zero if
$x=y^*$. Otherwise, exchanging $(x,y)$ with $(y^*,x^*)$ changes
the sign of the matrix unit and permits the choice $h(x)>|h(y)|$.
Then $x=p_i$ for some $i$. The root adds $1$ to coordinate $i$.
If $y$ belongs to another pair, the root also changes the coordinate
$j$ of that pair, with $h(p_j)<h(p_i)$. Dominance implies
$|m_j|\le m_i$ and $m_i\ge0$. If $y$ is fixed, the hypothesis for
the fixed point gives $m_i\ge0$. Thus the shifted weight satisfies
the hypotheses of the preceding proposition and is absent. The
root action on the weight line is therefore zero. $\square$

**Corollary.** Let $K$ be a connected compact Lie group whose
complexified Lie algebra is identified with the paired orthogonal
Lie algebra. Let $V$ be a smooth finite-dimensional irreducible
complex representation of $K$ whose joint weights on the paired
diagonal directions are integral and bounded in absolute value by
two. Suppose that the exterior powers of the given smooth defining
matrix action have weights as above in the chosen basis. Then $V$
embeds in the tensor product of the two exterior powers determined
by its highest weight, with a highest-weight vector mapping to the
corresponding basis tensor.

**Proof.** Choose a simultaneous diagonal eigenvector for which
the eigenvalue of $\operatorname{diag}(h)$ is maximal. The root
$\mathfrak{sl}_2$ relations give dominance. The preceding
propositions produce a one-dimensional highest-weight space of
the same weight in the two exterior degrees. The compact
highest-weight comparison gives the stated embedding. $\square$

**Corollary.** Suppose $r=s=k$. Assume each basis vector in an
isotropic pair is proportional to $e_{p_i}+c e_{q_i}$ for some
$c^2=-1$, where $(e_x)_{x\in J}$ is the original coordinate basis.
Then the weight line of $m$ is generated by the tensor square of a
wedge of $k$ such vectors from disjoint pairs in the support of $m$.

**Proof.** Equality of the two degrees implies that every nonzero
coordinate of $m$ has absolute value two. In both exterior factors
the unique subset therefore consists of the same oriented coordinates.
Taking the product of the proportionality factors in the wedge
gives the claimed generator. $\square$

**Corollary.** Suppose the special orthogonal group acts smoothly on the
exterior tensor square, and that the complexified Lie algebra is identified
with the paired orthogonal Lie algebra so that the diagonal directions act
with the incidence weights above. Fix an ordering of the $l$ positive
coordinates for which $h(p_i)>h(p_j)$ when $i<j$. For $0\le k\le l$ let
$m$ have value $2$ on the first $k$ coordinates and zero on the others.
In even dimension the final coordinate may also be multiplied by $-1$.
Then there is a basis tensor of weight $m$ whose compact orbit span is
irreducible and has highest weight $m$. Under the isotropic coordinate
basis hypothesis of the preceding corollary, the highest-weight line is
generated by the square of a wedge supported on disjoint coordinate pairs.
Each pair has first entry $p_i$ and second entry $q_i$ for an index $i$
in the support of $m$.

**Proof.** The support and the set of coordinates of absolute value two
both have cardinality $k$. If $i<j$, then $m_i\ge |m_j|$, since only
the last coordinate can be negative. In odd dimension all coordinates
are nonnegative. The highest-weight proposition gives a basis tensor
of weight $m$ annihilated by the positive root operators. The common
eigenspace of the diagonal operators is its line. Its compact orbit
span is irreducible by the
[[node:unitary_shimura.orthogonal_isotropic_root_spaces|common eigenline proposition]].
The preceding corollary gives the stated generator. The selected basis
indices lie in the support of $m$, so every retained coordinate pair
has the asserted endpoints. $\square$

**Corollary.** In the Cayley atlas of the real special orthogonal
group, the paired isotropic basis for the standard consecutive planes
gives the irreducible orbit of the preceding corollary, with its
highest-weight equations for the differentiated compact action.
The complexified comparison is $F\circ D$, where $F$ is the specified
paired comparison on complex skew matrices and $D$ is the complexification
of the Cayley differential. Its entries on a pure tensor $z\otimes X$
are $D(z\otimes X)_{ij}=z(2X)_{ij}$.

**Proof.** The paired comparison identifies the imaginary tangent of
the rotation in plane $(q_i,p_i)$ with the paired diagonal operator.
On the defining module the rotation acts on each paired basis
vector by the exponential of its corresponding weight multiplied
by $-it$. The action on the tensor of two basis wedges is therefore
the exponential of the sum of those weights. Differentiation
gives the incidence formula $w_i(S,T)$. The preceding corollary now
applies to the specified weight and to either sign in even middle
degree. $\square$

**Corollary.** Under the hypotheses of the orthogonal compact
exterior realization, suppose the simultaneous weights satisfy
$|m_i|\le q$ for an integer $q\le1$. The compact representation
admits an injective intertwiner into a single exterior power of
degree at most the number of paired coordinates. If $q=0$, the
degree is zero and the action is trivial.

**Proof.** The highest weight chosen in the spanning simultaneous
spaces satisfies the same bound. Its second exterior degree is the
number of weights of absolute value two and hence is zero. The
canonical equivalence $\bigwedge^0 W\simeq\mathbb C$ identifies the
second factor with the trivial scalar representation. Multiplication
by the scalar identifies the tensor with the first exterior power.
When $q=0$, every chosen weight is zero, so the first exterior degree
also vanishes. Injectivity of the resulting equivariant map into
a trivial representation implies triviality of the original action.
$\square$

**Corollary.** For the real special orthogonal compact group in its
Cayley atlas, choose paired plane coordinates and their isotropic
basis as above. A smooth irreducible representation whose
imaginary plane weights have absolute value at most one embeds
equivariantly into a single exterior power of the defining module.
If every paired-plane weight vanishes, the action is trivial.

**Proof.** The defining action of each plane rotation is diagonal
in the same isotropic basis, so the rotations commute by
faithfulness of the defining representation. The
[[node:unitary_shimura.periodic_simultaneous_weights|joint decomposition]]
with the given bound applies. The Cayley differential identifies its
operators with the paired diagonal generators. On every exterior tensor
basis, differentiation of the rotation phases gives the signed
incidence weights. The preceding corollary therefore applies.
$\square$

**Corollary.** For a finite coordinate set of cardinality $d$, a
smooth irreducible compact special orthogonal representation of
level at most one on a reference coordinate plane embeds into an
exterior power of degree at most $\lfloor d/2\rfloor$. If the level
on that plane is zero, the action is trivial.

**Proof.** Identify the coordinate set with $\{1,\ldots,d\}$, take
the consecutive paired coordinate planes, and transport their
isotropic basis along the identification. By the
[[node:unitary_shimura.type_a_compact_lie_algebra|plane conjugacy comparison]],
every paired rotation is conjugate to the reference rotation up to
parameter reversal. Conjugation preserves the spectrum and reversal
negates it. The previous corollary now applies to the
$\lfloor d/2\rfloor$ paired planes. $\square$

**Corollary.** For a smooth irreducible representation of the compact
orthogonal product, assume both reference long rotations have level
at most two. In its irreducible external tensor factorization, either
both factors embed in exterior powers of degree at most half their
respective dimensions, or one factor is trivial and the other has
level at most two on its reference plane. If a doubled positive
reference rotation has level at most two, the case where the negative
factor is trivial and the positive factor has level greater than one
is excluded.

**Proof.** The
[[node:unitary_shimura.orthogonal_rank_one_rotations|product weight bounds]]
give either bound one on both reference planes or bound zero on a
reference plane in one factor. Apply the preceding corollary with
the corresponding bound. In the presence of the doubled bound, the
positive factor has bound one and the case with trivial negative
factor is covered by the two exterior embeddings. $\square$
