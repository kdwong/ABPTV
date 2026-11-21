# Formalization sketch for ABPTV Proposition 5.2

Let \(\mathbf G\) be the split, simply connected, geometrically almost simple
real algebraic group, let \(\mathbf B\) be the given geometric Borel subgroup,
and let \(\vartheta\) be the algebraic involution for which the real form
defined by \(\vartheta\) followed by complex conjugation is compact.
Write \(G=\mathbf G(\mathbb R)\), \(B=\mathbf B(\mathbb R)\), and
\(\theta=\vartheta|_G\). Set \(K=G^\theta\), \(A=B\cap\theta(B)\),
and \(M=K\cap B\). The groups \(\widetilde K\) and \(\widetilde M\)
are the inverse images of \(K\) and \(M\) in the given connected nontrivial
double cover of \(G\).

## Current state

**Later formalization.** The proof of Proposition 5.2 uses
`exists_original_compatible_splitMaximalTorus`. The general theorem
`exists_stable_splitMaximalTorus_in_geometricBorel` is established in
`PseudosphericalExtension/OriginalCompatibleTorus.lean`. Its proof
uses the trace form of a faithful matrix representation, which is
nondegenerate on the full Lie algebra. The ordinary adjoint weight
decomposition of an initial split maximal torus gives the corresponding
positive root spaces after complexification. Compact conjugacy and
the trace orthogonal complement identify the intersection of the two
real Borel Lie algebras. This intersection is abelian, self-centralizing,
and negated by the involution, and its integration gives the required
stable split maximal torus.

The following paragraph records the state of the original sketch.

The original statement is recorded as
`exists_original_pseudospherical_compact_extension`. Its proof requires
`exists_stable_splitMaximalTorus_in_geometricBorel`, whose remaining
obligation is a common split geometrically maximal torus of
\(\mathbf B\) and \(\vartheta(\mathbf B)\).
The original Borel comparison already identifies \(A\) with the real
points of a supplied stable split geometrically maximal torus of
\(\mathbf B\). The extension on that split Cartan already constructs the
representation on the space of the inducing representation and identifies
restriction on isomorphism classes.

## Geometric assertion

**Proposition.** Under the original hypotheses, there is a split
geometrically maximal torus \(\mathbf T\subseteq\mathbf B\) such that
\(\vartheta(\mathbf T)=\mathbf T\).

**Proof.** The two real Borel subgroups are parabolic over
\(\mathbb R\). The common-torus theorem for rational parabolic subgroups
gives a maximal real split torus in their intersection. Its geometric
maximality follows from splitness of \(\mathbf G\). The comparison
`stable_splitTorus_of_le_geometricBorel_and_pullback` then gives the
required stability on real points, which is the form used by the original
Borel comparison. Since the real points of a split torus are Zariski
dense and \(\vartheta\) is involutive, this gives stability as an
algebraic subgroup. The common-torus step can also be obtained from
the following split reductive group results.
Every real Borel subgroup contains a split geometrically maximal torus,
and any two real Borel subgroups are conjugate as algebraic subgroups
by a real point of \(\mathbf G\). For a chosen such pair
\((\mathbf B,\mathbf T_0)\), the split Bruhat decomposition writes a
conjugating element as \(g=b_1nb_2\), where \(b_i\in B\) and
\(n\in N_{\mathbf G}(\mathbf T_0)(\mathbb R)\). The algebraic
conjugate \(b_1\mathbf T_0b_1^{-1}\) lies in both \(\mathbf B\)
and \(g\mathbf B g^{-1}\), because
\(g^{-1}b_1\mathbf T_0b_1^{-1}g=b_2^{-1}\mathbf T_0b_2\).
These are inclusions of algebraic subgroups. See
[Conrad–Feng, Corollary 7.1.5 and Theorems 10.3.1 and 10.3.6](https://math.stanford.edu/~conrad/249BW16Page/handouts/AMSalggroups2.pdf).

One may instead establish splitness directly from the original Borel
differential. Write \(\mathfrak g=\operatorname{Lie}(G)\),
\(\mathfrak b=\operatorname{Lie}(B)\subseteq\mathfrak g\),
\(\tau=d\theta_1\), and \(\mathfrak k=\ker(\tau-1)\).
Put \(r=\operatorname{rank}(\mathbf G)\) and let \(N\) be the
number of positive roots of a split Cartan. The split root decomposition
shows that the Killing form is nonnegative on the sum of the split Cartan
and the positive root spaces. The Cartan summand is positive definite,
the positive root sum is totally isotropic, and the two are orthogonal.
Since the Killing form is negative definite on \(\mathfrak k\), it
follows that \(\dim\mathfrak k\le N\).

Let \(\sigma\) be ordinary conjugation on \(\mathfrak g_{\mathbb C}\)
and \(\kappa=\tau\sigma\) the conjugation defining its compact
real form. Write \(\mathfrak b_0\) for the sum of the complexified
split Cartan and its positive root spaces, and \(\mathfrak n_0\) for
the positive root sum. Orthogonality of root spaces for the Killing form
\(Q\) gives \(\mathfrak b_0^{\perp_Q}=\mathfrak n_0\subseteq
\mathfrak b_0\). For any conjugate \(\mathfrak q\) of
\(\mathfrak b_0\), it follows that
\(\mathfrak q^{\perp_Q}\cap\kappa(\mathfrak q^{\perp_Q})=0\).
Indeed, a vector \(X\) in that intersection has
\(\kappa X\in\mathfrak q^{\perp_Q}\subseteq\mathfrak q\), so
\(Q(X,\kappa X)=0\). The Hermitian form
\(-Q(X,\kappa Y)\) is positive definite.
Consequently \(\mathfrak q+\kappa\mathfrak q=\mathfrak g_{\mathbb C}\).

This calculation also gives a route to the required conjugacy of
\(\mathfrak b_{\mathbb C}\) to \(\mathfrak b_0\).
Let \(U\) be the compact real form. Since
\(\mathfrak g_{\mathbb C}=\operatorname{Lie}(U)+\mathfrak b_0\)
as real vector spaces, the \(U\)-orbit of the subspace
\(\mathfrak b_0\) is open in its complex group orbit by the submersion
theorem. It is closed by compactness and hence equals that orbit by
connectedness. The top exterior power of each subspace embeds this orbit
in the projective space of the corresponding exterior power of
\(\mathfrak g_{\mathbb C}\). Lie's theorem gives an invariant complete
flag for the action of the solvable algebra
\(\mathfrak b_{\mathbb C}\) on that exterior power.
In the first member of this flag meeting the projective orbit, the
intersection lies in the affine chart complementary to the preceding
member. Every complex one-parameter exponential orbit in that intersection
is an entire curve with compact image in the affine chart, so it is
constant by Liouville's theorem. The resulting fixed line represents
a subalgebra \(\mathfrak q\) normalized by
\(\mathfrak b_{\mathbb C}\). The Lie algebra normalizer of
\(\mathfrak q\) is \(\mathfrak q\), by the root decomposition for
\(\mathfrak b_0\). The regular cocharacter filtration gives a smooth
connected solvable algebraic subgroup with Lie algebra
\(\mathfrak b_0\). After conjugation its Lie algebra contains
\(\mathfrak b_{\mathbb C}\). Tangent inclusion for the smooth
connected original Borel gives inclusion of algebraic subgroups, and
geometric Borel maximality gives equality. Thus the calculation above
applies to \(\mathfrak q=\mathfrak b_{\mathbb C}\).
Since \(\sigma\mathfrak b_{\mathbb C}=\mathfrak b_{\mathbb C}\),
it follows that \(\mathfrak b+\tau\mathfrak b=\mathfrak g\).
Conjugacy gives \(\dim_{\mathbb R}\mathfrak b
=\dim_{\mathbb C}\mathfrak b_0=r+N\). As
\(\dim\mathfrak g=r+2N\), the dimension formula gives
\(\dim(\mathfrak b\cap\tau\mathfrak b)=r\).

**Remark.** The projective invariance needed in the preceding argument
can also be obtained directly from tangent curves. Let \(\rho\) be
the exterior power of the adjoint representation used there and
choose \(v_0\ne 0\) on the line of \(\mathfrak b_0\). Give the
exterior power a \(U\)-invariant Hermitian norm. The set of complex
scalar multiples of \(\{\rho(u)v_0\mid u\in U\}\) is closed,
since the compact set of representatives has constant positive norm.
For \(X\in\mathfrak g_{\mathbb C}\) and \(u\in U\), write
\(\operatorname{Ad}(u^{-1})X=Y+Z\), with
\(Y\in\operatorname{Lie}(U)\) and \(Z\in\mathfrak b_0\).
If \(d\rho(Z)v_0=\lambda v_0\), the curve
\[
t\longmapsto e^{t\lambda}\rho(u\exp(tY))v_0
\]
lies among these scalar multiples and has derivative
\(d\rho(X)\rho(u)v_0\) at zero. Scalar multiplication gives the
corresponding tangent curve at every point of the closed set.
The distance to that set along an integral curve of \(d\rho(X)\)
satisfies Grönwall's inequality. At a closest point, compare the
integral curve with the available tangent curve through that point.
The difference of their derivatives is \(d\rho(X)\) applied to the
difference of the two points, so the right slope of the distance is
bounded by the operator norm times the distance. Thus the distance
remains zero. Applying this argument to every complex multiple of
\(X\) supplies projective invariance under the complex exponentials.

**Lemma.** Let \(V\) be a finite-dimensional real vector space,
\(s\in\operatorname{GL}(V)\) an involution, and \(W\subseteq V\)
a subspace such that \(W+sW=V\). If
\(\dim\ker(s-1)+\dim W\le\dim V\), then
\(s|_{W\cap sW}=-1\).

**Proof.** If \(v=u+sw\), with \(u,w\in W\), then
\(v=(u-w)+(w+sw)\). Hence \(W+\ker(s-1)=V\), and the dimension
inequality implies \(W\cap\ker(s-1)=0\). For \(x\in W\cap sW\),
the vector \(x+sx\) belongs to \(W\cap\ker(s-1)\) and therefore
vanishes. \(\square\)

Apply the lemma with \(s=\tau\) and \(W=\mathfrak b\).
The existing faithful matrix realization sends the intersection to
commuting real symmetric matrices. Simultaneous real diagonalization
therefore puts its exponential in a split diagonal torus. Take the
Zariski closure of this exponential in the original intersection of the
two algebraic Borels. It is a split torus, since the Zariski closure of a
diagonal exponential family is defined by the integral relations among
its linear weights. Its Lie algebra contains the original
\(r\)-dimensional intersection, so it is geometrically maximal.
Alternatively, maximality can be proved by computing a centralizer.
Put \(\mathfrak h=\mathfrak b\cap\tau\mathfrak b\).
The subspace \(\mathfrak h_{\mathbb C}\) meets
\(\mathfrak b_{\mathbb C}^{\perp_Q}\) trivially, by the same
positivity argument. It therefore maps isomorphically to
\(\mathfrak b_{\mathbb C}/\mathfrak b_{\mathbb C}^{\perp_Q}\).
Under conjugacy with \(\mathfrak b_0\), choose
\(X\in\mathfrak h_{\mathbb C}\) mapping to a regular element
\(H\) of the split Cartan. In the split root decomposition,
\(\operatorname{ad}(X-H)\) strictly increases the root grading
after transporting \(X\) to \(\mathfrak b_0\). The characteristic
polynomial of \(\operatorname{ad}X\) thus has zero as a root of
multiplicity \(r\). Its kernel contains the abelian subalgebra
\(\mathfrak h_{\mathbb C}\) of dimension \(r\), and hence equals it.
Every torus containing the constructed split torus has Lie algebra
centralizing \(X\). Equality of dimensions then gives equality of
the tori. \(\square\)

## Compact extension

For each root \(\alpha\) of the split Cartan \(A\), let
\(Z_\alpha\) be the infinitesimal generator of the normalized compact
root rotation of ABPTV, §4. Its endpoint at time \(\pi\) is
\(\widetilde m_\alpha=\exp(\pi Z_\alpha)\in\widetilde M\).
A pseudospherical representation of \(\widetilde M\) is an
irreducible finite-dimensional complex representation for which
\(-1\) is absent from the spectrum of every
\(\widetilde\delta(\widetilde m_\alpha)\). A pseudospherical
representation of \(\widetilde K\) is an irreducible smooth
finite-dimensional complex representation \(\mu\) such that
each eigenvalue of \(d\mu(Z_\alpha)\) has absolute value at most
\(1/2\). A representation is genuine if the nonidentity element of
the covering kernel acts as minus the identity.

**Proposition.** Every irreducible pseudospherical representation
\(\widetilde\delta\) of \(\widetilde M\) extends uniquely on its
representation space to a pseudospherical representation of
\(\widetilde K\). Restriction and extension are inverse bijections on
isomorphism classes.

**Proof.** Apply the original Borel comparison to the torus
constructed in the geometric assertion. The construction of the normalized
root family then identifies the compact root rotations and their endpoints
in the given cover. Geometric almost-simplicity gives simplicity of the
actual real Lie algebra.

For a genuine type the prescribed differential on each compact root
generator is the unique logarithm of its endpoint action with spectrum
in \(\{0,i/2,-i/2\}\), where the endpoint is taken at time \(\pi\).
The existing root-bracket comparisons show that these operators define
a Lie algebra representation. The descent argument uses the commuting
rotations of a strongly orthogonal root family and their periods to
obtain the representation of the given compact group. The endpoints
generate \(\widetilde M\), so equality there gives equality of the
full restriction with \(\widetilde\delta\). Irreducibility follows
because a \(\widetilde K\)-invariant subspace is
\(\widetilde M\)-invariant. The nongenuine case is supplied by the
level-zero extension theorem. Uniqueness follows from the prescribed
differential and connectedness of \(\widetilde K\). The existing
restriction equivalence identifies the resulting bijection with
actual restriction of representations. These steps are assembled in
`exists_pseudospherical_extension_of_geometricallyAlmostSimple`.
\(\square\)

**Corollary.** The extending type occurs with multiplicity one in the
compact realization of induction from \(\widetilde\delta\).

**Proof.** Frobenius reciprocity identifies its multiplicity space with
\(\operatorname{End}_{\widetilde M}(\widetilde\delta)\), which has
complex dimension one by Schur's lemma. For the smooth compact-finite
realization this is the assertion of
`finrank_intertwiningMap_smoothFiniteCoinduced_compact`.
[ABPTV, Proposition 5.2 and Definition 5.5](https://math.mit.edu/~dav/shimura.pdf).
\(\square\)

## Verification

Lean verifies the following auxiliary assertions with only
`propext`, `Classical.choice`, and `Quot.sound`. The sources
are retained under `../tmp/section5-extension-01a1c899/` relative to the
Langlands repository.

- `BorelOrthogonalSupplement.lean` proves that a subspace containing its
  bilinear orthogonal complement spans the ambient space together with its
  image under a semilinear map, provided the resulting sesquilinear
  pairing is anisotropic.
- `SplitCartanKillingSign.lean` proves the required dimension inequality
  for the fixed space of a Cartan involution and the sum of a split Cartan
  with its positive root spaces.
- `BorelCartanDimension.lean` proves the dimension lemma giving the
  action of the involution on the intersection.
- `JointEigenbasis.lean` proves simultaneous diagonalization for a
  commuting linear family of real symmetric matrices, including linearity
  of the eigenvalue functions.
- `DiagonalExponentialTorusCheck.lean` proves the real split-torus
  assertion for an entire diagonal exponential family in a closed
  algebraic matrix group. The lifted family separates regular functions
  on that torus.
- `BlockTriangularCharpoly.lean` proves invariance of the characteristic
  polynomial under perturbations that strictly increase degree. Its
  application to the adjoint endomorphism of a Cartan element proves
  the characteristic-polynomial identity used in the maximality argument.

The check of `exists_original_pseudospherical_compact_extension` accepts
the assembly through the compatible-torus assertion and reports
`sorryAx` in its transitive axioms. The unfinished assertion remains
the existence of a split geometrically maximal torus in the given Borel
and its Cartan transform.

The real algebraic construction in the sketch now has a checked proof
under the hypothesis that the Cartan differential negates the actual
Borel Lie intersection. It constructs a closed split torus contained in
the intersection of the original algebraic Borels and identifies the
image of its inclusion differential with the entire real Lie intersection.
For the latter equality, a real exponential line in a smooth closed
subgroup has its tangent in the image of that subgroup's inclusion.
Indeed the defining equations vanish on the line, so their derivatives
vanish there and the dual-number tangent factors through the subgroup.
These assertions are verified with the standard axioms in
`BorelIntersectionSplitTorusCheck.lean` and
`ClosedSubgroupExponentialDifferential.lean`.

`SplitBorelKillingOrthogonal.lean` verifies the Killing orthogonal
complement formula for the standard Cartan plus positive root spaces
and the normalizer assertion used in the complex orbit argument.
`ComplexifiedBorelIntersection.lean` verifies preservation of
dimension, descent of the spanning assertion, and preservation of
the intersection with the involutive transform. It also transfers the
self-centralizing property from a complex centralizer certificate to the
abelian real intersection. The complex projective
fixed-line lemma and the criterion for geometric maximality from an
algebraic point centralizer were verified in the concurrent
compact-extension work.

The sufficient criterion for the prescribed compatible torus is now
verified in `BorelCompatibleTorusReductionCheck.lean`. Negation and
self-centralization of the actual real Borel Lie intersection give
a geometrically maximal split torus in the given Borel with the
required stability under the involution. The checked argument applies
geometric maximality for a closed split torus with self-centralizing
real differential image. The positive Hermitian pairing of the
complexified Killing form and compact conjugation is verified in
`ComplexCartanHermitian.lean`. The closedness and Grönwall assertions
in the remark are verified in `CompactProjectiveOrbitCone.lean`
and `ClosedSetLinearFlow.lean`. Their application to the exponential
of a complex-linear endomorphism, regarded along a real parameter,
is verified in `CompactProjectiveOrbitFlow.lean`.

The implications of a complex Lie comparison have now been verified with
the standard axioms. In `ComplexBorelOrthogonalTransport.lean`, let
$W=\mathfrak b_{\mathbb C}$, let $W'=\theta_{\mathbb C}W$, and write
$W^\perp$ for the annihilator under the complexified Killing form.
If $W^\perp\subseteq W$, then $W+W'=\mathfrak g_{\mathbb C}$ and
$W=(W\cap W')\oplus W^\perp$. The compact conjugation interchanges
$W$ and $W'$, and positivity rules out nonzero vectors in the
annihilator of their sum or in $(W\cap W')\cap W^\perp$.

`ComplexBorelRegularCentralizer.lean` verifies the existence of an
element with centralizer equal to an abelian complement to the positive
root sum in an automorphic image of the standard Borel. The projection
of a regular Cartan element to this complement changes its adjoint
endomorphism by a strictly degree-increasing term. The multiplicity of
zero in the characteristic polynomial therefore bounds the dimension
of its centralizer by the dimension of the complement.

`SplitBorelComplexification.lean` identifies the complexification of
the real split Cartan plus positive root spaces with the corresponding
complex sum, and proves that a regular real Cartan element has nonzero
real root evaluations after complexification. Thus
`SplitBorelComparisonConsequences.lean` derives both negation and
self-centralization of the actual real Lie intersection from a
complex Lie-algebra conjugacy with the standard split Borel.
The fixed-space dimension bound in this theorem follows from
the real split root decomposition and the equality of the two Borel
dimensions under the given conjugacy. No dimension formula for the
prescribed geometric Borel has yet been established from its defining
maximality alone.

The remaining comparison must identify the Lie algebra of the
prescribed Borel, after complexification, with a conjugate of the
standard split Borel. A route after Lie inclusion is to integrate the
inclusion along a neighbourhood of the identity in the real points of
the prescribed Borel. A smooth integral affine real subgroup has
Zariski-dense complexifications of its real points in any such
neighbourhood. This gives inclusion of its complexification in the
conjugate of the standard algebraic filtration subgroup. Geometric
maximality gives equality because the standard filtration subgroup
has solvable complex points and is smooth and geometrically connected.
The resulting algebraic conjugacy identifies the cotangent spaces at
the identity over $\mathbb C$, and flat scalar extension identifies
those dimensions with the real tangent dimensions. The existing
`existsUnique_real_imaginary_tangent` in
`AlgebraicAdjointTangent.lean` describes the complex tangent through
the two real tangent vectors. Alternatively
`Ideal.tensorCotangentEquiv` in Mathlib gives the corresponding
cotangent comparison for the extended augmentation ideal.

The open-neighbourhood factorization and induced inclusion of complex
algebraic subgroups are verified in `ComplexBorelSchemeInclusion.lean`.
`AugmentationCotangent.lean` verifies that an augmentation-preserving
isomorphism of the scalar-extended coordinate algebras gives equality
of the original cotangent dimensions. It also verifies that
derivations to the ground field form the dual of the augmentation
cotangent space. The comparison with the identity augmentations
of the actual complexified subgroup schemes remains to be assembled.

The compact induction multiplicity assertion
`finrank_intertwiningMap_smoothFiniteCoinduced_compact` was checked
from its current source with only the standard axioms.

The geometric maximality deduction is verified in
`ComplexBorelMaximality.lean`. The equality of the real tangent
dimensions of smooth affine groups with isomorphic complexifications
is verified in `ComplexificationTangentDimension.lean`. Thus
`ComplexBorelDimensionFromScheme.lean` upgrades the inclusion of
complexified Lie algebras to equality when the corresponding
complexified subgroup schemes are conjugate.

The conditional compatible-torus theorem in
`BorelCompatibleTorusFromComplexComparison.lean` is verified under
the original almost-simple hypothesis and the explicit complex
Lie-algebra comparison. The standard real filtration subgroup is
constructed in `StandardSplitBorelFiltration.lean` from a regular
element of the differential of a split torus, provided that
differential image is a split Cartan.

For the initial torus, `MatrixExponentialSemisimpleMembership.lean`
proves that the exponential line of the semisimple part lies in the
original complex algebraic group. In
`SplitTorusZeroWeightFromJordan.lean`, nondegeneracy of the trace form
on the zero weight space reduces equality of that space with the
torus differential to containment of the semisimple parts in the
differential. `JointRealMatrixFamily.lean` verifies simultaneous
diagonalization with the split torus differential.
`SplitTorusExponentialLog.lean` recovers a real torus logarithm by
reflecting the point at half the parameter and squaring. The
small-parameter comparison of diagonal entries is verified in
`DiagonalExponentialStrip.lean`. The containment of the semisimple
parts follows from geometric maximality in the verified
SemisimpleExponentialMaximalSplitTorus.lean. InitialSplitMaximalTorusCartan.lean verifies that the differential
of the initial geometrically maximal split torus is a split Cartan.

The coordinating proof verifies the compact conjugate Lie inclusion
and the induced equality of the complexified subgroup schemes.
The deduction of a compatible torus in the prescribed Borel from
the initial split Cartan property has also passed its axiom check.
Proposition 5.2 remains staged at the compatible-torus assertion.
