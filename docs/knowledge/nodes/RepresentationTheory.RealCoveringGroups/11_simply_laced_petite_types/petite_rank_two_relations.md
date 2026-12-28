---
id: unitary_shimura.petite_rank_two_relations
title: The rank-two relation for petite compact representations
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.petite_rotation_differential
- unitary_shimura.petite_weyl_definition
- unitary_shimura.compact_positive_root_basis
- unitary_shimura.pseudospherical_quarter_equivariance
- unitary_shimura.tensor_product_irreducibility
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 11.1 and Example 11.4, pp. 729–730
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRankTwoRelations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RootPairSign
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductWeylSign
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RootChambers
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRootPlanes
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteCompactLinearAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteSimplyLacedRankTwo
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTensorRankTwo
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteForward
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteNormalizerExtension
  declarations:
  - Langlands.RealCoveringGroups.containsRootPairSign_dual_iff_of_braid
  - Langlands.RealCoveringGroups.isPetiteWeylRepresentation_dual_iff_of_equal_rootLengths
  - Langlands.RealCoveringGroups.genuine_halfRotations_anticommute_of_odd_pairingIn
  - Langlands.RealCoveringGroups.isPetiteWeylRepresentation_of_petite_normalizerTensor_extension
  - Langlands.RealCoveringGroups.exists_petite_normalizerTensor_equiv_of_petite
  - Langlands.RealCoveringGroups.not_even_pairingIn_iff_areAdjacentRoots
  - Langlands.RealCoveringGroups.isEmpty_embeddedG2_of_equal_rootLengths
  - Langlands.RealCoveringGroups.weylGroup_braid_of_odd_pairingIn
  - Langlands.RealCoveringGroups.petite_compact_rankTwo_relation_iff_of_odd_pairingIn
  - Langlands.RealCoveringGroups.petite_tensor_bracket_eq_quarter_conjugation
  - Langlands.RealCoveringGroups.petite_rankTwo_double_bracket
  - Langlands.RealCoveringGroups.petite_rankTwo_quarter_conjugation
  - Langlands.RealCoveringGroups.petite_rankTwo_bracket_eq_quarter_conjugation
  - Langlands.RealCoveringGroups.rankTwo_alternating_sum_eq_zero_iff
  - Langlands.RealCoveringGroups.petite_rankTwo_relation_iff
  - Langlands.RealCoveringGroups.petite_compact_rankTwo_relation_iff
  - Langlands.RealCoveringGroups.petite_compact_rankTwo_tensor_relation_iff
  - Langlands.RealCoveringGroups.containsRootPairSign_externalTensor_left_iff
  - Langlands.RealCoveringGroups.containsRootPairSign_weylGroupToPerm_iff
  - Langlands.RealCoveringGroups.exists_weyl_translate_simple_span
  - Langlands.RealCoveringGroups.exists_weyl_simple_pair_subgroup_of_adjacent
  - Langlands.RealCoveringGroups.IsPetiteWeylRepresentation.not_containsRootPairSign_of_adjacent
  - Langlands.RealCoveringGroups.compactRootBracket_of_equal_rootLengths
  - Langlands.RealCoveringGroups.compactRootBracket_and_doubleBracket_of_equal_rootLengths
  - Langlands.RealCoveringGroups.exists_lieHom_agreeing_with_petiteQuarters
verification:
  alignment: pending
---

# The rank-two relation for petite compact representations

**Lemma.** Let $`A,B,S,T`$ be endomorphisms of a complex vector space $`V`$.
Suppose that $`A^2=B^2=-1`$, $`AB=-BA`$, $`S^2=T^2=1`$, and $`STS=TST`$.
Suppose also that $`A`$ commutes with $`S`$ and $`T`$, and that $`B`$ commutes with
$`S`$. Put $`X=A(S-\frac12)`$ and $`Y=B(T-\frac12)`$. Then

$$
[X,[X,Y]]+Y=2B(1-S-T+ST+TS-STS),
$$

where $`[U,V]=UV-VU`$ is the commutator. The left-hand side vanishes if and
only if the simultaneous $`(-1)`$-eigenspace of $`S`$ and $`T`$ is zero.

**Proof.** Write $`U=S-\frac12`$ and $`V_0=T-\frac12`$. The commutation
hypotheses imply

$$
[AU,BV_0]=AB(UV_0+V_0U),\qquad
[AU,[AU,BV_0]]=-B(U^2V_0+2UV_0U+V_0U^2).
$$

Substituting $`S^2=1`$ into the second equality gives the displayed identity.
Equivalently, for the doubled operators $`2X,2Y`$ the identity is

$$
[2X,[2X,2Y]]+4(2Y)=16B(1-S-T+ST+TS-STS).
$$

Put $`P=1-S-T+ST+TS-STS`$. The involution and braid relations give
$`SP=TP=-P`$, so the image of $`P`$ lies in the simultaneous negative eigenspace.
On that eigenspace $`P`$ is multiplication by $`6`$. Thus $`P=0`$ if and only if
the simultaneous negative eigenspace is zero. Since $`B^{-1}=-B`$, this is
equivalent to the vanishing of the double-bracket relation. $`\square`$

**Lemma.** In the notation of the preceding lemma, set $`Q=S(1+A)/\sqrt2`$
and $`P=1-S-T+ST+TS-STS`$. Then

$$
QYQ^{-1}-[X,Y]=-ABP.
$$

**Proof.** The relations give $`Q^{-1}=S(1-A)/\sqrt2`$ and
$`(1+A)B(1-A)=2AB`$. With $`U=S-\frac12`$ and $`V_0=T-\frac12`$, commutation
therefore gives $`QYQ^{-1}=ABSV_0S`$ and $`[X,Y]=AB(UV_0+V_0U)`$.
Expanding the difference and using $`S^2=1`$ gives the formula.
The corresponding identity with integral coefficients is obtained by
multiplying both sides by $`4`$. $`\square`$

**Corollary.** Let $`E`$ be a representation of a Weyl group $`W`$, and let
$`\alpha,\beta`$ be roots with both mutual Cartan integers equal to $`-1`$.
Let $`F\ne0`$ be a complex vector space with operators $`A,B`$ satisfying
$`A^2=B^2=-1`$ and $`AB=-BA`$. On $`E\otimes F`$, let $`A,B`$ act on $`F`$ and let
$`S,T`$ be the actions of the corresponding reflections on $`E`$. Then the
double-bracket relation of the lemma holds if and only if the restriction
of $`E`$ to $`\langle s_\alpha,s_\beta\rangle`$ contains no copy of its sign
representation.

**Proof.** The reflections are involutions. Conjugating a root reflection
by another reflection gives the reflection in the transformed root.
Since $`s_\alpha\beta=s_\beta\alpha=\alpha+\beta`$, the braid relation holds.
The determinant of a root reflection is $`-1`$, since the reflection acts
as the identity on its reflecting hyperplane and negates its root. Thus
the determinant sign representation sends both generators to $`-1`$.
A nonzero vector spans a copy of sign precisely when both generators
negate it. The action of $`w\in W`$ carries this simultaneous eigenspace to
the corresponding eigenspace for the conjugate reflections. The alternating
sum on $`E\otimes F`$ is the alternating sum on
$`E`$ tensored with $`1_F`$. Since $`F\ne0`$, it vanishes precisely when the
alternating sum on $`E`$ vanishes. The lemma now applies. $`\square`$

**Lemma.** Let $`\Delta`$ be a base of a finite reduced crystallographic
root system in a real vector space, let $`W`$ be its Weyl group, and let $`U`$
be a subspace spanned by roots. There exist $`w\in W`$ and a subset
$`J\subseteq\Delta`$ such that
$`U=\mathrm{span}_{\mathbb R}(wJ)`$.

**Proof.** Choose a functional $`f`$ on the root space that vanishes on
$`U`$ and is nonzero on every root outside $`U`$. Such a functional is
obtained on the quotient by $`U`$ by avoiding the finitely many proper
hyperplanes of functionals vanishing on the nonzero root images.
Choose $`w`$ maximizing the sum of $`f(w\alpha)`$ over the positive roots.
Right multiplication by a simple reflection preserves the positive
roots other than the corresponding simple root and negates that root.
Maximality therefore implies $`f(w\alpha)\geq 0`$ for every $`\alpha\in\Delta`$.

Let $`J`$ consist of the simple roots on which $`f\circ w`$ vanishes. If
$`w\beta\in U`$ for a root $`\beta`$, then the simple-root coefficients of
$`\beta`$ all have the same weak sign. Since $`f(w\beta)=0`$, every simple
root with nonzero coefficient belongs to $`J`$. Thus all roots in $`U`$ lie
in the span of $`wJ`$. Conversely, $`wJ\subset U`$ by the choice of $`f`$, so
the two spans coincide. $`\square`$

**Corollary.** Suppose that all roots have equal length. The reflection
subgroup generated by any adjacent pair of roots is Weyl-conjugate to the
reflection subgroup generated by a pair of adjacent simple roots. Thus a
petite Weyl representation contains no copy of the sign representation on
the reflection subgroup of any adjacent pair of roots.

**Proof.** By the preceding lemma the plane of the pair is Weyl-conjugate
to the plane spanned by two simple roots $`\alpha,\beta`$. A root
$`m\alpha+n\beta`$ in that plane has integral coefficients. If the root
lies outside the two simple-root directions, both its Cartan integers
with $`\alpha`$ and $`\beta`$ lie between $`-1`$ and $`1`$. When $`\alpha,\beta`$
are orthogonal, these inequalities force $`m=n=0`$. When they are adjacent,
the inequalities are $`|2m-n|\leq1`$ and $`|2n-m|\leq1`$. They force
$`m=n=1`$ or $`m=n=-1`$ for a nonzero root. Thus an adjacent pair in the plane
uses two of the three directions $`\alpha,\beta,\alpha+\beta`$. Any two
corresponding reflections generate the same group, since
$`s_{\alpha+\beta}=s_\alpha s_\beta s_\alpha=s_\beta s_\alpha s_\beta`$.
The sign character is invariant under Weyl conjugation. The assertion
now follows from [[node:unitary_shimura.petite_weyl_definition|Definition 9.1]]. $`\square`$

**Lemma.** Retain the normalized compact root family and faithful smooth
realization of the [[node:unitary_shimura.pseudospherical_quarter_equivariance|quarter-rotation comparison]],
and suppose that all roots have equal length. Write $`Z_\alpha`$ for the tangent of the normalized
rotation $`\gamma_\alpha`$, and put $`q_\alpha=\gamma_\alpha(\pi/2)`$ and
$`p=\langle\beta,\alpha^\vee\rangle`$. If $`p`$ is even, then
$`[Z_\alpha,Z_\beta]=0`$ and $`\mathrm{Ad}(q_\alpha)Z_\beta=Z_\beta`$.
If $`p`$ is odd, then
$`[Z_\alpha,Z_\beta]=\mathrm{Ad}(q_\alpha)Z_\beta`$.

**Proof.** Put $`L=\mathrm{ad}(Z_\alpha)`$ and $`Y=Z_\beta`$. The
adjoint formula for a normalized maximal-length root rotation is

$$
\mathrm{Ad}(\gamma_\alpha(t))Y
=Y+\sin(t)LY+(1-\cos(t))L^2Y,
\qquad L^3=-L.
$$

The endpoint at $`t=\pi`$ acts on $`Y`$ by $`(-1)^p`$. Evaluation at $`\pi`$
therefore gives $`2L^2Y=((-1)^p-1)Y`$. If $`p`$ is even, then $`L^2Y=0`$
and $`L^3=-L`$ gives $`LY=0`$. Evaluation at $`\pi/2`$ then gives
$`\mathrm{Ad}(q_\alpha)Y=Y`$. If $`p`$ is odd, then $`L^2Y=-Y`$,
so evaluation at $`\pi/2`$ gives $`\mathrm{Ad}(q_\alpha)Y=LY`$.
$`\square`$

**Proposition.** In the setting of the preceding lemma, let $`N`$ be a
subgroup of $`\widetilde K`$ containing all $`q_\alpha`$, and let $`\tau`$ be a
complex representation of $`N`$ such that $`Q_\alpha^4=-1`$ for every root
$`\alpha`$, where $`Q_\alpha=\tau(q_\alpha)`$. Set

$$
T_\alpha=\frac{Q_\alpha-Q_\alpha^{-1}}{\sqrt2}-\frac{Q_\alpha^2}{2}.
$$

Suppose that $`[T_\alpha,T_\beta]=Q_\alpha T_\beta Q_\alpha^{-1}`$ for odd
$`\langle\beta,\alpha^\vee\rangle`$. There exists a real Lie algebra
homomorphism $`D`$ from $`\mathrm{Lie}(\widetilde K)`$ to the complex
endomorphisms of the representation space, with $`D(Z_\alpha)=T_\alpha`$
for every root $`\alpha`$.

**Proof.** Prescribe $`D`$ linearly on the positive-root basis. The
normalized rotations for opposite roots coincide up to reversal of
parameter. The prescription for $`T_\alpha`$ changes sign under inversion
of $`Q_\alpha`$, since $`Q_\alpha^{-2}=-Q_\alpha^2`$. Thus it gives
$`D(Z_\alpha)=T_\alpha`$ also at negative roots. Conjugation by a normalized
quarter rotation carries a root rotation to the rotation of the
reflected root, up to reversal. On differentiation the same relation
holds for the tangents, and the prescription for $`T_\alpha`$ respects
conjugation and reversal. Consequently

$$
D(\mathrm{Ad}(q_\alpha)Z_\beta)=Q_\alpha T_\beta Q_\alpha^{-1}.
$$

For even $`\langle\beta,\alpha^\vee\rangle`$, the compact bracket formula
shows that $`\mathrm{Ad}(q_\alpha)Z_\beta=Z_\beta`$. Hence $`Q_\alpha`$
commutes with $`T_\beta`$, and so does the expression $`T_\alpha`$ in
$`Q_\alpha`$ and $`Q_\alpha^{-1}`$. Both brackets vanish in this case. For an
odd Cartan integer, the compact bracket formula and the hypothesis give
$`D([Z_\alpha,Z_\beta])=[T_\alpha,T_\beta]`$. Bilinearity extends the
identity from the positive-root basis to the full Lie algebra.
$`\square`$


**Corollary.** Suppose all roots have the same length. An odd Cartan
integer occurs precisely for a pair of independent nonorthogonal roots.
For such a pair, the double-bracket criterion applies to either sign of
the Cartan integer. If the Weyl factor is petite, the bracket of the two
prescribed differentials equals conjugation of the second differential
by the first quarter rotation.

**Proof.** The possible pairs of mutual Cartan integers are
$`(0,0)`$, $`(1,1)`$, $`(-1,-1)`$, $`(2,2)`$, and $`(-2,-2)`$.
A pair is linearly dependent precisely when the product of its Cartan
integers is $`4`$. Thus the odd pairs are exactly the independent
nonorthogonal pairs. In the positive case, replace one root by its
negative to verify the length-three braid relation, since a root and its
negative define the same reflection. The double-bracket criterion then
applies to the two tensor operators. For a petite Weyl factor, the
rank-two sign exclusion holds for every such pair by the Weyl conjugacy
of the corresponding reflection subgroups. Hence the alternating sum
vanishes on the Weyl factor and on the tensor product, and the
quarter-conjugation identity gives the assertion. $`\square`$

**Corollary.** For a finite-dimensional Weyl representation and a pair
of roots whose reflections satisfy the length-three braid relation,
the restriction to the generated subgroup contains sign if and only
if the contragredient restriction contains sign.

**Proof.** The transpose of the alternating sum is the alternating sum
for the two dual operators. Indeed, both reflections are involutions
and transposition exchanges the two terms of degree two. The
alternating sum vanishes precisely when its transpose vanishes.
Apply the simultaneous negative eigenspace criterion on both spaces.
$`\square`$

**Corollary.** Suppose that all roots have the same length and that each
half rotation squares to the covering involution. If the normalizer
tensor representation with a genuine pseudospherical compact factor
extends to a genuine petite compact representation, its Weyl factor is
petite. The dual Weyl factor is also petite.

**Proof.** For a pair with odd Cartan integer, conjugation by the first
half rotation inverts the second. Its square acts by $`-1`$, so the two
half-rotation operators anticommute. The adjoint sine and cosine
formula evaluated at $`\pi`$ gives
$`[Z_\alpha,[Z_\alpha,Z_\beta]]=-Z_\beta`$.
Differentiation preserves this identity. The quarter-rotation formula
expresses the differentiated operators on the tensor space, so the
double-bracket criterion excludes sign on the two Weyl reflections.
Every adjacent pair in the base has odd Cartan integer, and there are
no embedded $`G_2`$ subsystems. The preceding duality corollary gives
the assertion for the dual. $`\square`$

**Proposition.** Let $`W`$ and $`W_1`$ be Weyl groups, let $`H`$ be a group,
and let $`p:W\to W_1\times H`$ be a homomorphism. Suppose two root
reflections of $`W`$ map to $`(s,1)`$ and $`(t,1)`$, where $`s,t`$ are root
reflections of $`W_1`$. Let $`U`$ be a complex representation of $`W_1`$ and
let $`V`$ be a nonzero complex representation of $`H`$. The restriction
of $`p^*(U\otimes V)`$ to the subgroup generated by the two reflections
contains sign if and only if the restriction of $`U`$ to $`\langle s,t\rangle`$
contains sign.

**Proof.** In each representation the sign condition is equivalent
to the existence of a nonzero simultaneous $`(-1)`$-eigenvector of the
two reflection operators. The operators on the tensor product are
$`s\otimes 1`$ and $`t\otimes 1`$. Apply the criterion for common
eigenvectors on a tensor factor. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/11_simply_laced_petite_types/petite_rank_two_relations.md) includes supplementary proofs for this entry.
