---
id: unitary_shimura.parabolic_compact_differential
title: Differentiation in the Compact Realization of Parabolic Induction
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_coinduction_exactness
  - unitary_shimura.smooth_locally_finite_differential
  - unitary_shimura.compact_adjoint_variation
  - unitary_shimura.cartan_fixed_lie_structure
  - unitary_shimura.opposite_cocharacter_filtrations
  - unitary_shimura.cocharacter_conjugation
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactBracket
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteTensorProductDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactMixed
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactEvaluationCovariance
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjointDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactLieAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactTangentGeometry
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactIntersection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviBorelLieStructure
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicCompactLieAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicFiltrationGeometry
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactInductionNaturality
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicInducedMaps
  declarations:
    - Langlands.RealCoveringGroups.compactCoinducedEvaluation
    - Langlands.RealCoveringGroups.compactCoinducedEvaluation_differential
    - Langlands.RealCoveringGroups.existsUnique_parabolicCompactDifferentialAtIdentity
    - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_tprod
    - Langlands.RealCoveringGroups.parabolicCompactActionOfEvaluation
    - Langlands.RealCoveringGroups.parabolicCompactActionOfEvaluation_apply
    - Langlands.RealCoveringGroups.parabolicCompactActionOfEvaluation_covariant
    - Langlands.RealCoveringGroups.parabolicCompactActionOfEvaluation_compact
    - Langlands.RealCoveringGroups.parabolicCompactActionOfEvaluation_map_lie_of_mixed
    - Langlands.RealCoveringGroups.contMDiff_lieAdjoint_apply
    - Langlands.RealCoveringGroups.complexifiedGroupAdjoint
    - Langlands.RealCoveringGroups.complexifiedGroupAdjoint_map_lie
    - Langlands.RealCoveringGroups.complexifiedGroupAdjointLieEquiv
    - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_complexifiedGroupAdjoint
    - Langlands.RealCoveringGroups.complexifiedGroupAdjoint_compact_tangent
    - Langlands.RealCoveringGroups.finiteRepresentationDifferential_tprod_tmul
    - Langlands.RealCoveringGroups.smoothLocallyFiniteDifferential_bilinear
    - Langlands.RealCoveringGroups.parabolicCompactActionOfEvaluation_mixed
    - Langlands.RealCoveringGroups.parabolicCompactEvaluation_covariant
    - Langlands.RealCoveringGroups.parabolicCompactEvaluation_liftBaseChange_covariant
    - Langlands.RealCoveringGroups.finiteRepresentationDifferential_complexifiedGroupAdjoint
    - Langlands.RealCoveringGroups.exists_parabolicCompactLieAction_of_evaluation
    - Langlands.RealCoveringGroups.exists_tangent_inf_of_eq_ambient
    - Langlands.RealCoveringGroups.range_homLieDifferential_inf_eq
    - Langlands.RealCoveringGroups.surjective_parabolicCompactTangentSum_of_le
    - Langlands.RealCoveringGroups.exists_involution_algebraicRealPointCentralizer
    - Langlands.RealCoveringGroups.exists_compactRealForm_algebraicRealPointCentralizer
    - Langlands.RealCoveringGroups.exists_lieGroup_parabolic_compact_intersection
    - Langlands.RealCoveringGroups.exists_lieGroup_originalBorel_centralizer_intersection
    - Langlands.RealCoveringGroups.exists_originalParabolicCompactLieAction
    - Langlands.RealCoveringGroups.exists_lieGroup_cocharacterFiltration_compact_intersection
    - Langlands.RealCoveringGroups.borel_le_imaginaryParameterFiltration_of_ranges
    - Langlands.RealCoveringGroups.exists_lieGroup_coverPreimage_compact_intersection
    - Langlands.RealCoveringGroups.parabolicCompactInduction_intertwines_of_evaluation
    - Langlands.RealCoveringGroups.parabolicCompactInduction_coindMap_intertwines
    - Langlands.RealCoveringGroups.parabolicCompactInduction_eval_of_tangent_sum
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Normalized parabolic induction in equations (8.2)(a) and (8.3)(a)
---

# Differentiation in the Compact Realization of Parabolic Induction

Let \(i:C\to K\) be a smooth homomorphism of real Lie groups. Let
\(\rho\) be a smooth locally finite representation of \(C\) on \(V\).
Write \(W\) for the
[[node:unitary_shimura.compact_coinduction_exactness|smooth locally finite space of equivariant functions]]
on \(K\) with values in \(V\), and write \(\pi\) for the right
translation action. Put \(\mathrm{ev}(f)=f(1)\) for \(f\in W\).

**Proposition.** Let \(P,K\subset G\) be subgroups of a finite-dimensional
real Lie group, with finite-dimensional Lie structures on \(P\), \(K\),
and \(C=P\cap K\), their inherited topologies, and smooth inclusions
into \(G\). If \(Y\in\operatorname{Lie}(P)\) and
\(Z\in\operatorname{Lie}(K)\) have the same image in
\(\operatorname{Lie}(G)\), then they are the images of a vector in
\(\operatorname{Lie}(C)\). If a Lie subgroup \(B\subset P\) with the
inherited topology has tangent image spanning \(\operatorname{Lie}(G)\)
together with the image of \(\operatorname{Lie}(K)\), then the tangent
images of \(P\) and \(K\) span \(\operatorname{Lie}(G)\).

**Proof.** The exponential line of the common image lies in \(C\) by
naturality of the exponential. Regard this line as a continuous map
into \(C\). The inclusion of \(C\) into \(G\) has injective differential
because its kernel is trivial. Smooth cancellation for this inclusion
shows that the line in \(C\) is smooth at zero. Its derivative maps to
the common image in \(\operatorname{Lie}(G)\). The injectivity of the
inclusion differentials for \(P\) and \(K\) identifies its two images
with \(Y\) and \(Z\). For the spanning assertion, the inclusion of
\(B\) into \(G\) factors through \(P\). The map \(B\to P\) is a
continuous homomorphism of finite-dimensional real Lie groups and is
therefore smooth. The chain rule gives the required inclusion of
tangent images. \(\square\)

**Proposition.** Let \(G\) be a smooth affine real algebraic group with an
algebraic involution \(\theta\). Put \(K=G(\mathbb R)^\theta\). Let
\(P\) be a subgroup of \(G(\mathbb R)\), and assume
\(P\cap\theta(P)=Z_G(s)(\mathbb R)\) for some \(s\in G(\mathbb R)\) such
that \(\theta(s)=s^{-1}\) and the algebraic centralizer \(Z_G(s)\) is smooth.
Then \(P\cap K\) has an embedded Lie structure with its inherited topology.

**Proof.** An element centralizing \(s\) is sent by \(\theta\) to an
element centralizing \(s^{-1}\) and hence centralizing \(s\). This
argument holds on scheme-valued points, so the universal property of
the centralizer restricts \(\theta\) to an involution of \(Z_G(s)\).
Its algebraic fixed subgroup is smooth by the smoothness theorem for
involutive equalizers in characteristic zero. Its real points map
into \(P\cap K\). Conversely, an element of \(P\cap K\) belongs to
\(\theta(P)\) because it is fixed, so it belongs to the real points of
the centralizer and is fixed by the restricted involution. Thus the
image is exactly \(P\cap K\). The closed subgroup inclusion induces
the asserted Lie structure on that image. \(\square\)

If the complex real form of the original involution is compact, then
the restricted involution on $Z_G(s)$ also has compact real form. Its
complex real form is the inverse image of the original one by the
closed embedding on complex points. The fixed subgroup on real
points is consequently compact by the
[[node:unitary_shimura.cartan_fixed_lie_structure|fixed subgroup comparison]].

For the filtration subgroup of a cocharacter of a Cartan-stable split
torus, take \(s\) to be its value at a real unit greater than one. The
[[node:unitary_shimura.opposite_cocharacter_filtrations|opposite filtration comparison]]
supplies the centralizer identity, and the same involution inverts \(s\).
The diagonal realization gives smoothness of \(Z_G(s)\). For a smooth
double cover, inverse image commutes with intersection, and the covering
Lie structure on the inverse image of \(P\cap K\) makes the inclusion
into the covering group a smooth embedding.

Under dominance of the imaginary parameter for the chosen positive
system, the positive Borel root sum lies in the nonnegative root sum of
the filtration subgroup. With the two differential image descriptions,
the [[node:unitary_shimura.cocharacter_conjugation|algebraic subgroup inclusion theorem]]
then gives inclusion of the original geometrically connected Borel in
the filtration subgroup.

**Proposition.** Evaluation satisfies
\[
\mathrm{ev}\bigl(d\pi(di(Z))f\bigr)=d\rho(Z)\,\mathrm{ev}(f)
\qquad(Z\in\operatorname{Lie}(C),\ f\in W).
\]
Suppose \(a:\mathfrak p\to\mathfrak g\) and
\(b:\operatorname{Lie}(K)\to\mathfrak g\) are real-linear maps with
spanning images. Assume there is a real-linear map
\(j:\operatorname{Lie}(C)\to\mathfrak p\) such that, whenever
\(a(Y)=b(X)\), there is \(Z\in\operatorname{Lie}(C)\) with
\(j(Z)=Y\) and \(di(Z)=X\). Let
\(d:\mathfrak p\to\operatorname{End}_{\mathbb C}(V)\) be real linear
and satisfy \(d(j(Z))=d\rho(Z)\) for all \(Z\).
Then there is a unique real-linear map
\[
D:\mathfrak g\longrightarrow\operatorname{Hom}_{\mathbb C}(W,V)
\]
satisfying \(D(a(Y))=d(Y)\circ\mathrm{ev}\) and
\(D(b(X))=\mathrm{ev}\circ d\pi(X)\).

**Proof.** Equivariance of the functions gives
\(\mathrm{ev}(\pi(i(c))f)=\rho(c)\,\mathrm{ev}(f)\) for every \(c\in C\).
The [[node:unitary_shimura.smooth_locally_finite_differential|differential of a smooth locally finite representation]]
commutes with both restriction and this intertwiner. This gives the
first formula. For \(a(Y)=b(X)\), apply that formula to \(Z\) as in
the hypothesis. The two prescribed maps agree on \(Y,X\). Thus
their sum vanishes on the kernel of \((Y,X)\mapsto a(Y)+b(X)\).
It descends to \(\mathfrak g\), and surjectivity of the sum gives
uniqueness. \(\square\)

**Proposition.** Suppose that \(a\) and \(b\) are the differentials of
smooth homomorphisms \(p:P\to G\) and \(u:K\to G\), respectively,
and that \(p\circ j_0=u\circ i\) for a homomorphism \(j_0:C\to P\).
Assume that the images of \(a\) and \(b\) span \(\operatorname{Lie}(G)\).
If \(D\) satisfies the two evaluation formulas of the preceding
proposition and the inducing differential \(d\) satisfies
\[
d(\operatorname{Ad}(j_0(c))Y)\rho(c)=\rho(c)d(Y)
\qquad(c\in C,\ Y\in\operatorname{Lie}(P)),
\]
then for all \(c\in C\), \(X\in\operatorname{Lie}(G)\), and \(f\in W\),
\[
D(\operatorname{Ad}(u(i(c)))X)\bigl(\pi(i(c))f\bigr)=\rho(c)D(X)f.
\]

**Proof.** By the tangent sum it suffices to consider \(X=a(Y)\) and
\(X=b(Z)\). If \(X=a(Y)\), functoriality of the adjoint action
identifies \(\operatorname{Ad}(u(i(c)))a(Y)\) with
\(a(\operatorname{Ad}(j_0(c))Y)\). Apply the parabolic evaluation formula,
equivariance of \(\mathrm{ev}\), and the given covariance of \(d\).
If \(X=b(Z)\), use \(\operatorname{Ad}(u(i(c)))b(Z)=b(\operatorname{Ad}(i(c))Z)\).
The compact evaluation formula and covariance of \(d\pi\) give
\(\mathrm{ev}(\pi(i(c))d\pi(Z)f)\), which equals
\(\rho(c)\mathrm{ev}(d\pi(Z)f)\). \(\square\)

The extension of \(D\) to \(\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(G)\)
satisfies the same identity for the complexified adjoint action. On a
pure tensor the assertion is the real identity multiplied by its
complex scalar, and pure tensors span the complexified Lie algebra.

**Proposition.** Let \((A,\alpha)\) be a finite-dimensional smooth
complex representation of \(K\). Suppose that
\(D:A\to\operatorname{Hom}_{\mathbb C}(W,V)\) is complex linear and
satisfies
\[
D(\alpha(i(c))X)\bigl(\pi(i(c))f\bigr)=\rho(c)D(X)f
\qquad(c\in C,\ X\in A,\ f\in W).
\]
There is a complex-linear map \(T:A\to\operatorname{End}_{\mathbb C}(W)\)
given by
\[
(T(X)f)(k)=D(\alpha(k)X)(\pi(k)f).
\]
It satisfies \(\pi(k)T(X)=T(\alpha(k)X)\pi(k)\) for all \(k\in K\).
If a real-linear map \(b:\mathfrak k\to A\) intertwines the adjoint
action of \(K\) on \(\mathfrak k=\operatorname{Lie}(K)\) with \(\alpha\)
and \(D(b(X))=\mathrm{ev}\circ d\pi(X)\), then \(T(b(X))=d\pi(X)\).

**Proof.** For \(f\in W\), choose a finite-dimensional smooth
\(K\)-subrepresentation \(S\) containing \(f\). The tensor product
\(A\otimes S\) is smooth, since its orbit maps in tensor product
coordinates are products of the orbit coordinates of the factors.
The restriction of \(D\) to \(A\otimes S\) is a \(C\)-intertwiner by
the given identity. Compact Frobenius reciprocity sends it to a
\(K\)-intertwiner \(A\otimes S\to W\). Its value at \(X\otimes f\)
is the displayed formula. This proves membership in \(W\). The
formula gives linearity and compact covariance.

For \(X\in\mathfrak k\), use \(\alpha(k)b(X)=b(\operatorname{Ad}(k)X)\).
The value of \(T(b(X))f\) at \(k\) is then
\(\mathrm{ev}(d\pi(\operatorname{Ad}(k)X)\pi(k)f)\).
By covariance of the differentiated compact action this equals
\(\mathrm{ev}(\pi(k)d\pi(X)f)=(d\pi(X)f)(k)\).
\(\square\)

**Proposition.** In the preceding reconstruction, let \(A\) be a
complex Lie algebra and suppose \(d\alpha(Z)X=[b(Z),X]\) for all
\(Z\in\mathfrak k\) and \(X\in A\). Under the stated hypotheses for
agreement in compact directions, one has
\[
T([b(Z),X])=[T(b(Z)),T(X)].
\]

**Proof.** Fix \(f\in W\) and a smooth finite-dimensional compact
subrepresentation \(S\) containing \(f\). Covariance makes the linear
map \(A\otimes S\to W\) given by \(X\otimes w\mapsto T(X)w\) an
intertwiner. In finite-dimensional coordinates the ordinary product
rule gives
\[
d(\alpha\otimes\pi|_S)(Z)(X\otimes f)
 = d\alpha(Z)X\otimes f+X\otimes d\pi(Z)f.
\]
By naturality under the intertwiner this gives
\(d\pi(Z)T(X)f=T(d\alpha(Z)X)f+T(X)d\pi(Z)f\).
Substitute \(d\alpha(Z)X=[b(Z),X]\) and \(d\pi(Z)=T(b(Z))\).
\(\square\)

**Proposition.** Let \(A\) in the preceding proposition be a complex Lie
algebra, and assume that each \(\alpha(k)\) preserves the Lie bracket.
Let \(a:\mathfrak p\to A\) be a Lie algebra homomorphism and \(b:Q\to A\) a
complex-linear map from a complex vector space. Assume that the images
of \(a\) and \(b\) span \(A\). Suppose there is a complex Lie algebra
homomorphism \(d:\mathfrak p\to\operatorname{End}_{\mathbb C}(V)\) such that
\(D(a(p))=d(p)\circ\mathrm{ev}\) for all \(p\in\mathfrak p\). If
\(T([b(q),X])=[T(b(q)),T(X)]\) for all \(q\in Q\) and \(X\in A\),
then \(T\) preserves the Lie bracket on \(A\).

**Proof.** Set \(B(X,Y)=T([X,Y])-[T(X),T(Y)]\). This is a bilinear
alternating map. For \(p,p'\in\mathfrak p\), the formula for evaluation at the
identity gives \(\mathrm{ev}\circ T(a(p))=d(p)\circ\mathrm{ev}\).
Consequently \(\mathrm{ev}\circ B(a(p),a(p'))=0\), since \(a\) and \(d\)
preserve the bracket. The hypothesis on \(b\) and the spanning condition
give \(\mathrm{ev}\circ B(X,Y)=0\) for all \(X,Y\in A\). By compact
covariance, for every \(k\in K\) and \(f\in W\) one has
\[
(B(X,Y)f)(k)=\mathrm{ev}\bigl(B(\alpha(k)X,\alpha(k)Y)\pi(k)f\bigr)=0.
\]
Thus \(B(X,Y)=0\) for all \(X,Y\). \(\square\)

In particular, if \(Q=\mathbb C\otimes_{\mathbb R}\mathfrak k\) and
\(d\alpha(Z)X=[b(1\otimes Z),X]\) for all \(Z\in\mathfrak k\) and
\(X\in A\), the mixed identity on \(Q\) follows from the real compact
identity by complex linearity. Under the spanning and evaluation
hypotheses the reconstructed operator map is then a Lie algebra action.

**Proposition.** Let \(G\) be a finite-dimensional real Lie group and
\(u:K\to G\) a smooth homomorphism of real Lie groups. Put
\(\mathfrak g_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\operatorname{Lie}(G)\).
For every \(k\in K\), let \(\alpha(k)\) be the complexification of
the differential of conjugation by \(u(k)\) at the identity. Then
\(\alpha\) is a smooth representation of \(K\) by complex Lie algebra
automorphisms of \(\mathfrak g_{\mathbb C}\), and
\[
\alpha(k)(1\otimes du(X))=1\otimes du(\operatorname{Ad}(k)X)
\qquad(k\in K,\ X\in\operatorname{Lie}(K)).
\]

**Proof.** Conjugation by \(u(k)\) defines a smooth family of Lie group
automorphisms with common fixed point \(1\in G\). Differentiating this
family in the second variable at \(1\) gives smooth orbit maps on
\(\operatorname{Lie}(G)\). Extending scalars gives smooth orbit maps on
\(\mathfrak g_{\mathbb C}\). The composition law for conjugations and
functoriality of the differential give the representation law. The
differential of each conjugation preserves the real Lie bracket, hence
its complexification preserves the complex Lie bracket. Finally,
\(u\) intertwines conjugation by \(k\) with conjugation by \(u(k)\).
Differentiating that identity gives the displayed formula. \(\square\)

**Corollary.** Suppose that there is a smooth homomorphism from \(G\)
into the group of units of a complete normed real algebra whose
differential at the identity is injective. Then for every
\(Z\in\operatorname{Lie}(K)\) and \(X\in\mathfrak g_{\mathbb C}\),
\[
d\alpha(Z)X=[1\otimes du(Z),X].
\]

**Proof.** The differential in the direction \(Z\) is the derivative
along \(t\mapsto\exp_K(tZ)\) at zero. Functoriality of the exponential
sends this curve to \(t\mapsto\exp_G(t\,du(Z))\). The
[[node:unitary_shimura.compact_adjoint_variation|derivative of the real adjoint orbit]]
along the latter curve is the bracket with \(du(Z)\). On pure tensors
this formula extends by multiplication by the complex scalar.
Complex linearity then gives the identity on
\(\mathfrak g_{\mathbb C}\). \(\square\)

**Proposition.** Let \(B\subset P\subset G\) and \(K\subset G\) be
finite-dimensional real Lie subgroups with inherited topologies and
smooth inclusions. Suppose that \(C=P\cap K\) has the same properties
and that the tangent images of \(B\) and \(K\) span \(\mathfrak g\).
Assume that \(G\) has a smooth homomorphism into the group of units of a
complete normed real algebra whose differential is injective. Let
\(\rho\) be a smooth locally finite representation of \(C\), and let
\(\delta:\mathfrak p_{\mathbb C}\to\operatorname{End}_{\mathbb C}(V)\)
be a Lie algebra action. Assume that \(\delta\) agrees with \(d\rho\)
on \(\operatorname{Lie}(C)\) and is covariant under \(C\). Then the
compact realization \(W\) has a \(\mathfrak g_{\mathbb C}\)-action
covariant under \(K\), agreeing with \(d\pi\) on \(\mathfrak k\),
and with \(\delta\) on \(\mathfrak p\) after evaluation at the identity.

**Proof.** The inclusion of \(B\) into \(P\) gives the parabolic
tangent sum, and the tangent intersection identifies the common
directions with the image of \(\operatorname{Lie}(C)\). Construct the
identity evaluation on the real tangent space and extend it complex
linearly. The tangent sum remains surjective after extension of
scalars. The covariance of \(\delta\) gives covariance of the
evaluation. Reconstruction with the actual complexified adjoint
representation gives the operators on \(W\). The adjoint differential
formula and the mixed commutator give their Lie bracket identity by
the bracket criterion. The two evaluation formulas and compact
covariance give the asserted compatibilities. \(\square\)



**Proposition.** Let $B$ be a smooth closed Borel subgroup of a smooth
affine real algebraic group $G$. Let $T$ be a split torus in $B$ and
let $s$ be the image of an exponential in $T(\mathbb R)$. The subgroup
$B(\mathbb R)\cap Z_{G(\mathbb R)}(s)$ admits an inherited embedded
Lie group structure with smooth inclusion and injective differential
at every point.

**Proof.** The algebraic centralizer inside $B$ is smooth by the
split-torus centralizer theorem. The closed inclusions of the centralizer
in $B$ and of $B$ in $G$ give a closed immersion into $G$. Its real
points embed smoothly with injective differential. Their image is
the stated intersection, since the original Borel inclusion is
injective and preserves the commutation relation. $\square$

**Proposition.** Let $P$ and $K$ be Lie subgroups of a finite-dimensional
real Lie group $G$. Give $P$, $K$, and $Pcap K$ their inherited topologies
and Lie group structures with smooth inclusions into $G$. The image of
the differential of the inclusion $Pcap K	o G$ is the intersection
of the differential images of $P	o G$ and $K	o G$.

**Proof.** The inclusions of $Pcap K$ into the factors are smooth
and the chain rule gives one inclusion. Conversely, a vector in
both images defines an ambient one-parameter subgroup lying in both
factors by naturality of the exponential. Its derivative, taken in
$Pcap K$, maps to the given vector. $square$

**Proposition.** Let $W_1,W_2$ be two smooth locally finite compact
realizations for the same compact group $K$. Their inducing spaces are
$V_1,V_2$, and their right translation actions are $\pi_1,\pi_2$.
Let $T_i$ be a complex linear map from $\mathfrak g_{\mathbb C}$ to
$\operatorname{End}_{\mathbb C}(W_i)$, covariant under the same action
of $K$ on $\mathfrak g_{\mathbb C}$. Let $a\colon\mathfrak p\to\mathfrak g$
and $b\colon\mathfrak k\to\mathfrak g$ have images spanning
$\mathfrak g$. Assume that $T_i$ agrees with $d\pi_i$ on the image
of $b$, and that evaluation at the identity sends $T_i(a(Y))$ to
$d_i(Y)$ on $V_i$ for every $Y\in\mathfrak p$.
Suppose that $Q\colon W_1\to W_2$ intertwines the $K$-actions and that
there is a complex linear map $F\colon V_1\to V_2$ with
$$
(Qw)(1)=F(w(1)),\qquad Fd_1(Y)=d_2(Y)F
$$
for all $w\in W_1$ and $Y\in\mathfrak p$. Then
$QT_1(X)=T_2(X)Q$ for every $X\in\mathfrak g_{\mathbb C}$.

**Proof.** Evaluation of the asserted identity at $1\in K$ follows
on $a(\mathfrak p)$ from the hypotheses on $F$. On $b(\mathfrak k)$
it follows from naturality of the smooth locally finite differential.
The spanning assumption and complex linearity give the identity
after evaluation at $1$ for all $X$. For $k\in K$, evaluation at
$k$ is evaluation at $1$ after right translation by $k$. Covariance
of the two operator maps and equivariance of $Q$ therefore give the
identity at $k$. $\square$

In particular, pointwise application of an inducing intertwiner
commuting with the parabolic differentials gives a map commuting with
the reconstructed ambient actions. The same criterion applies to
the compact comparison in stages when evaluation at the inner
identity intertwines the corresponding inducing evaluations.

**Proposition.** Let $K$ be a real Lie group with Lie algebra
$\mathfrak k$. Let $W$ be the smooth locally finite part of
coinduction from a representation of a subgroup of $K$ on a
complex vector space $V$. Write $\pi$ for right translation and
$d\pi$ for its differential. Let $\mathfrak g,\mathfrak p$ be
real vector spaces and let $a\colon\mathfrak p\to\mathfrak g$,
$b\colon\mathfrak k\to\mathfrak g$ be linear maps. Let $\alpha$
be a representation of $K$ on $\mathfrak g_{\mathbb C}$ and
let $T\colon\mathfrak g_{\mathbb C}\to\operatorname{End}_{\mathbb C}(W)$
be complex linear and satisfy
$\pi(k)T(X)=T(\alpha(k)X)\pi(k)$ for all $k$ and $X$. Suppose that
$T(b(Z))=d\pi(Z)$ for all $Z\in\mathfrak k$ and that
$(T(a(Y))v)(1)=d(Y)v(1)$ for a complex linear map
$d\colon\mathfrak p_{\mathbb C}\to\operatorname{End}_{\mathbb C}(V)$
and for all $Y\in\mathfrak p$ and $v\in W$.
Suppose $k\in K$, $X\in\mathfrak g$,
$Y\in\mathfrak p$, and $Z\in\mathfrak k$ satisfy
$\alpha(k)X=a(Y)+b(Z)$. Then for every $v\in W$,
$$
(T(X)v)(k)=d(Y)v(k)+\big(d\pi(Z)\pi(k)v\big)(1).
$$

**Proof.** Evaluate $\pi(k)T(X)v$ at $1$. By covariance this
equals the evaluation of $T(\alpha(k)X)\pi(k)v$ at $1$.
The prescribed evaluation on $a(\mathfrak p)$ and the compact
differential on $b(\mathfrak k)$ give the two terms. $\square$
