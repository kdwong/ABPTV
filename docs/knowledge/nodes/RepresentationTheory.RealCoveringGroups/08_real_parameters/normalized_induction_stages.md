---
id: unitary_shimura.normalized_induction_stages
title: The Normalizing Character in Induction in Stages
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.coinduced_transitivity
- unitary_shimura.compact_coinduction_exactness
- unitary_shimura.normalized_principal_series
- unitary_shimura.normalized_parabolic_inducing_action
- unitary_shimura.parabolic_compact_differential
- unitary_shimura.cocharacter_conjugation
- unitary_shimura.central_double_cover_definition
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCoinductionStages
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCompactFactorization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSubgroupLieStructure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviInducingRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviInducingRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCoverInducingRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedFactorInducingMaps
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviInducingKernelRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviBorelCompactIntersection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviBorelProjectionKernel
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactInductionStages
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactStagesCoefficientEquiv
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PrincipalStagesCompactComparison
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedNormalizedStages
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInductionTransport
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalStagesEvaluation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PrincipalStagesLeviEvaluation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedPrincipalStagesComparison
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalStagesCompactData
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRestrictionAlong
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalStagesRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PrincipalStagesFromSmoothFactors
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PrincipalStagesLieTransport
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelStagesNormalization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviPositiveRoots
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicKernelInBorel
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLeviRetractionKernel
  declarations:
  - Langlands.RealCoveringGroups.scalarCharacterTwist
  - Langlands.RealCoveringGroups.coinducedTwistedTransitivity
  - Langlands.RealCoveringGroups.coinducedTwistedTransitivity_apply
  - Langlands.RealCoveringGroups.coinducedTwistedTransitivity_eval
  - Langlands.RealCoveringGroups.mem_kFiniteVectors_coinducedTwistedTransitivity_iff
  - Langlands.RealCoveringGroups.contMDiff_coinducedTwistedTransitivity_iff
  - Langlands.RealCoveringGroups.splitExponentialCharacter
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation_union
  - Langlands.RealCoveringGroups.normalizedInductionStages
  - Langlands.RealCoveringGroups.subgroup_comap_section_comap_eq_of_ker_le
  - Langlands.RealCoveringGroups.exists_smooth_leviBorelCompactFactors
  - Langlands.RealCoveringGroups.exists_smooth_leviBorelCompactFactors_of_injective_mfderiv
  - Langlands.RealCoveringGroups.exists_levi_inducing_data_of_ambient_factorization
  - Langlands.RealCoveringGroups.exists_originalLevi_inducing_data_of_ambient_factorization
  - Langlands.RealCoveringGroups.exists_originalCoveringLevi_inducing_data_of_ambient_factorization
  - Langlands.RealCoveringGroups.borelCartanCoordinates_pullback_of_localDiffeomorph
  - Langlands.RealCoveringGroups.exists_connectedFactor_normalized_inducing_maps
  - Langlands.RealCoveringGroups.exists_levi_inducingKernel_topology_of_parabolic_retraction
  - Langlands.RealCoveringGroups.exists_lieGroup_comap_subtype_of_inf
  - Langlands.RealCoveringGroups.exists_mulEquiv_leviBorelCompactIntersection
  - Langlands.RealCoveringGroups.exists_equiv_smoothCompactCoinduced_comp_inducing
  - Langlands.RealCoveringGroups.leviBorelProjectionKernelHomeomorph
  - Langlands.RealCoveringGroups.exists_equiv_normalizedCoinduced_via_levi
  - Langlands.RealCoveringGroups.coinduced_normalized_stages_eval_of_compact_agreement
  - Langlands.RealCoveringGroups.exists_equiv_smoothCompactCoinduced_inStages
  - Langlands.RealCoveringGroups.exists_equiv_compactInductionStages_of_coefficients
  - Langlands.RealCoveringGroups.exists_equiv_principalStagesCompact
  - Langlands.RealCoveringGroups.rightTranslationDerivative_normalized_stages_eval
  - Langlands.RealCoveringGroups.exists_differentiatedInducedAction_transport
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation_eq_leviTwist
  - Langlands.RealCoveringGroups.subgroup_le_ker_of_preconnected_discrete
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation_eq_leviTwist_of_borel_factors
  - Langlands.RealCoveringGroups.imaginaryLevi_positiveRoots_partition
  - Langlands.RealCoveringGroups.originalNormalizedPrincipalStages_parabolic_evaluation_at_compact
  - Langlands.RealCoveringGroups.originalNormalizedPrincipalStages_parabolic_evaluation
  - Langlands.RealCoveringGroups.originalNormalizedPrincipalStages_parabolic_evaluation_on_levi
  - Langlands.RealCoveringGroups.differentiatedPrincipalStages_parabolic_of_intertwining_equiv
  - Langlands.RealCoveringGroups.exists_leviStageCompactIntersection
  - Langlands.RealCoveringGroups.exists_equiv_smoothCompactRestrictionAlong
  - Langlands.RealCoveringGroups.exists_equiv_smoothCompactRestriction_piSubgroups
  - Langlands.RealCoveringGroups.exists_inducedCompactOrbit_of_restriction_equiv
  - Langlands.RealCoveringGroups.exists_equiv_ambientPrincipalStagesRestriction
  - Langlands.RealCoveringGroups.exists_equiv_leviPrincipalStagesRestriction
  - Langlands.RealCoveringGroups.exists_equiv_principalStagesCompact_of_smooth_factors
  - Langlands.RealCoveringGroups.exists_differentiatedPrincipalStages_of_compactEquiv
  - Langlands.RealCoveringGroups.originalLeviRetraction_ker_le_borelRadical
  - Langlands.RealCoveringGroups.exists_homeomorph_coveringLeviRetraction_kernel
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 8, normalized induction in stages before equation (8.2)
---

# The Normalizing Character in Induction in Stages

Let \(\phi:B\to P\) and \(\psi:P\to G\) be group homomorphisms. Let
\(\chi:P\to\mathbb C^\times\) be a character, and let \(\sigma\) be a
representation of \(B\). The twist of a representation by a character
multiplies each operator by the corresponding character value.

**Proposition.** On equivariant functions, induction from \(B\) to \(P\),
followed by twisting by \(\chi\) and induction to \(G\), is isomorphic to
induction from \(B\) to \(G\) of \(\sigma\) twisted by \(\chi\circ\phi\).
The isomorphism preserves finiteness under the right action of any
subgroup of \(G\). If \(P,G\) are real Lie groups, the space of
\(\sigma\) is a complex normed vector space, and \(\psi\) and \(\chi^{-1}\)
are smooth, then \(f\) is smooth if and only if \((p,g)\mapsto F(g)(p)\)
is smooth.

**Proof.** For an iterated equivariant function \(F\), put \(f(g)=F(g)(1)\).
The intermediate equivariance gives
\[f(\psi(p)g)=\chi(p)F(g)(p).\]
In particular, for \(p=\phi(b)\), the inner equivariance gives
\(f(\psi(\phi(b))g)=\chi(\phi(b))\sigma(b)f(g)\). Conversely,
\(F(g)(p)=\chi(p)^{-1}f(\psi(p)g)\) satisfies the two equivariance laws.
The assignments are linear inverses and intertwine right translation.
They identify the spans of the respective subgroup orbits, so the
dimensions of these spans agree. The formula for \(F(g)(p)\) proves
joint smoothness from smoothness of \(f\). The formula for \(f(g)\)
proves the converse by evaluation at \(p=1\).
\(\square\)

**Corollary.** Suppose the original split logarithm on \(B\) is the
restriction along \(\phi\) of a homomorphism \(\ell:P\to\mathfrak a\),
with \(\mathfrak a\) written additively. Write the given positive roots as
a disjoint union \(S\sqcup T\), with \(S\) the positive Levi roots and
\(T\) the positive roots of the unipotent radical. Put
\(\rho_T=\tfrac12\sum_{\alpha\in T}\alpha\). The normalized inducing
representation for \(S\sqcup T\) is the normalized inducing representation
for \(S\) twisted by the restriction of \(p\mapsto e^{\rho_T(\ell(p))}\).
The preceding proposition gives induction in stages with this intermediate
normalizing character.

**Proof.** The half-sum over a disjoint union is the sum of the half-sums.
The equality follows from the exponential addition law. \(\square\)

For the original covering Levi, the normalized Cartan retraction on the
inverse image of the Levi Borel commutes with projection to the original
finite Cartan. The original logarithm pulls back along the Borel projection,
and the lifted retraction kernel is simply connected and locally path
connected. These assertions apply when the ambient inducing kernel is
contractible and the connected parabolic retraction kernel lies in the Borel.

For the identity component of a linear factor, the inverse-image Borel and
compact subgroup inclusions are open embeddings into the original subgroups.
The normalized Borel factor lies in the connected retraction kernel. The
compact factor of an element in the identity component is then also in that
component. This gives the smooth factors in the pulled-back charts. The
restricted retraction retains the original kernel, and the logarithmic
differential is the original differential composed with the tangent
isomorphism of the Borel inclusion. This gives both its surjectivity and
the trace equality for the original positive roots.

For a dominant imaginary parameter, the sets $S$ and $T$ are
respectively the positive roots with zero imaginary coroot value and
the roots with strictly positive imaginary coroot value. Dominance
gives a nonnegative value on each positive root. The criterion for
membership in the span of the vanishing simple coroots shows that
every root with strictly positive value belongs to the positive
system. Thus the two sets are disjoint and their union is the
positive system. The complementary sum agrees with the sum over the
roots with strictly positive imaginary coroot value, since the root
map to linear forms is injective.

**Proposition.** Let $p\colon P\to L$ be a surjective homomorphism
with a homomorphic section $s\colon L\to P$, and let $B\subset P$
contain $\ker p$. Then $B=p^{-1}(D)$ for $D=s^{-1}(B)$. Let
$j\colon P\to G$ be a homomorphism, let $\sigma$ be a complex
representation of $D$, and let $\chi$ be a complex character of $P$.
An equivariant function on $G$ with values in the induction of
$\sigma$ to $L$, inflated by $p$ and twisted by $\chi$, corresponds
to an equivariant function on $G$ with coefficient
$\chi|_B\otimes(\sigma\circ p|_B)$. The isomorphism intertwines right
translation. If $F$ denotes the iterated function and $f$ its image,
then
$$
f(g)=F(g)(1),\qquad f(j(x)g)=\chi(x)F(g)(p(x)).
$$

**Proof.** Since $x\,s(p(x))^{-1}$ belongs to $\ker p$, an element $x$
belongs to $B$ if and only if $s(p(x))$ does. Thus $B=p^{-1}(D)$.
Pullback identifies the equivariant functions on $L$ with the
equivariant functions on $P$ having coefficient $\sigma\circ p|_B$.
Apply the preceding transitivity isomorphism to this identification.
The second formula follows from the left $P$-equivariance of $F$.
$\square$

For the original normalized inducing coefficients, the finite Cartan
projection and split logarithm on $B$ are compared with those on $D$
along $p|_B$. If both are pullbacks and
$\chi(b)=\exp(\rho_T(\ell_D(p(b))))$ for every $b\in B$, then the
normalized inducing coefficient for $S\sqcup T$ is the pullback of
the normalized coefficient for $S$ twisted by $\chi|_B$. This is the
exponential addition law applied on $B$.

**Proposition.** Let $q\colon B\to D$ have a homomorphic section
$i\colon D\to B$. Let $r\colon B\to T_0$ be a Cartan projection with
$\ker q\subseteq\ker r$. Suppose that the finite Cartan projection
$m\colon B\to M$ is trivial on $\ker q$ and that the split logarithm
$\ell_B\colon B\to\mathfrak a$ is trivial on $\ker r$.
Suppose that each $r(b)$ is of the form
$r(k a(X))$ for a compact Cartan element $k$ and a split Cartan element
$a(X)$, where $\ell_B(k)=0$ and $\ell_B(a(X))=X$. Let $\chi_B$ be a
character of $B$ trivial on the compact Cartan and on $\ker r$, and
suppose that $\chi_B(a(X))=e^{\rho_T(X)}$ for every $X\in\mathfrak a$.
Then the normalized inducing coefficient on $B$ for $S\sqcup T$ is
the pullback under $q$ of the coefficient for $S$ on $D$, using
$m\circ i$ and $\ell_B\circ i$, twisted by $\chi_B$.

**Proof.** For each $b\in B$, the element $i(q(b))b^{-1}$ belongs to
$\ker q$. Hence $m(i(q(b)))=m(b)$ and $r(i(q(b)))=r(b)$, so the
split logarithm has the same value on $i(q(b))$ and $b$. Choose $k$
and $X$ as in the statement.
Since $k a(X)b^{-1}\in\ker r$, the character and logarithm on $b$
are $e^{\rho_T(X)}$ and $X$, respectively. Thus
$\chi_B(b)=e^{\rho_T(\ell_B(b))}$, and the preceding normalization
identity applies. $\square$

On a covering Borel, the triviality of the finite Cartan projection
on the Levi kernel follows if that kernel is preconnected and the
finite Cartan projection is continuous into a discrete group. Its
image is preconnected, so the projection is constant on the kernel
and takes the identity value there.
If $B=p^{-1}(D)$ and $q=p|_B$, the inclusion $B\subseteq P$
identifies $\ker q$ homeomorphically with $\ker p$. Every element
of $\ker p$ already maps to the identity of $D$. The maps in both
directions preserve the inherited topologies.

**Proposition.** Let $i\colon M\to C$ and $j\colon C\to K$ be
homomorphisms of groups, with $C$ and $K$ Lie groups and $j$ smooth.
Let $\sigma$ be a complex representation of $M$. On the smooth
locally finite compact realizations, induction from $M$ to $C$
followed by induction from $C$ to $K$ is isomorphic to induction
along $j\circ i$. The comparison uses evaluation at the identity of
$C$.

**Proof.** Algebraic transitivity and coefficient inclusion intertwine
the $K$-actions, so they preserve smooth finite orbit subspaces. For
the converse, take a smooth locally finite function on $K$ and apply
the inverse of algebraic transitivity. The resulting iterated function
is smooth locally finite under $K$. For each $k\in K$, its value at $k$
is evaluation at the identity of its right translate by $k$. This
evaluation intertwines the action of $C$ after restricting the right
translation action along $j$. The finite smooth orbit of the translate
restricts to a finite smooth $C$-representation. Its image under
evaluation is a finite smooth subspace of the inner coefficient
representation. Thus every inner value belongs to its smooth locally
finite part. The pointwise inclusion of that part is injective and
intertwines the outer actions, so it also reflects smooth local
finiteness. $\square$

**Corollary.** Let $U$ be a representation of $C$ and let $a$ be an
isomorphism from $U$ to the smooth locally finite part of the inner
induction. Then the smooth locally finite induction of $U$ along
$j$ is isomorphic to the smooth locally finite induction of $\sigma$
along $j\circ i$. The isomorphism sends $v$ to the function
$k\mapsto (a(v(k)))(1)$.

**Proof.** Applying $a$ and its inverse to each function value gives
inverse equivariant maps. Each map carries a finite smooth invariant
subspace to a finite smooth invariant subspace. Compose the resulting
isomorphism with the transitivity isomorphism. $\square$

**Proposition.** Let $j\colon B\to G$, $u\colon K\to G$,
$i\colon C\to K$, and $r\colon C\to B$ be homomorphisms, with
$j\circ r=u\circ i$. Suppose that for all $b\in B$ and $k\in K$ with
$j(b)=u(k)$ there exists $c\in C$ with $r(c)=b$ and $i(c)=k$. Suppose
that $B,G,K$ are real Lie groups, $u$ is smooth, and there are smooth
maps $b_0\colon G\to B$ and $k_0\colon G\to K$ such that
$j(b_0(g))u(k_0(g))=g$ for all $g\in G$. Let $\sigma$ be a smooth
finite-dimensional complex representation of $B$. Restriction along
$u$ identifies the smooth $K$-finite functions induced from $\sigma$
along $j$ with the smooth locally finite part of the functions induced
from $\sigma\circ r$ along $i$.

**Proof.** The inverse of restriction sends $w$ to the function
$g\mapsto \sigma(b_0(g))w(k_0(g))$. If $g=j(b)u(k)=j(b')u(k')$,
then $j(b^{-1}b')=u(kk'^{-1})$. By the hypothesis on equal pairs there
is $c\in C$ with $b'=br(c)$ and $k=i(c)k'$. The equivariance of
$w$ gives $\sigma(b)w(k)=\sigma(b')w(k')$. Thus the extension is
independent of the factorization, is $B$-equivariant, and intertwines
right translation by $K$. Its smoothness follows from the displayed
extension formula. Restriction is smooth because $u$ is smooth.
Both maps preserve compact finiteness. For finite-dimensional
coefficients, smoothness and compact finiteness together are
equivalent to membership in the smooth locally finite part.
$\square$

For subgroups $L\subseteq P\subseteq G$ and $K\subseteq G$, suppose
$P\cap K\subseteq L$ and $p\colon P\to L$ is a retraction. Put
$B=p^{-1}(D)$ for a subgroup $D\subseteq L$. If $b\in B$ and $k\in K$
have the same image in $G$, that image lies in $P\cap K$ and is fixed
by $p$. It therefore lies in $D\cap(L\cap K)$. Conversely each
element of $D\cap(L\cap K)$ gives such a pair. If $\chi$ is a character
of $P$ trivial on $L\cap K$, the restriction of
$b\mapsto\chi(b)\sigma(p(b))$ to this common subgroup is the restriction
of $\sigma$. These are the equal-pair and coefficient identities for
the preceding proposition with the ambient subgroup inclusions.
With smooth ambient factor maps and smooth inducing action, the
proposition therefore gives the ambient compact restriction with
coefficient $\sigma|_{D\cap(L\cap K)}$. For the Levi, apply the same
proposition to $D,L\cap K\subseteq L$. Its equal-pair condition holds
by definition of the intersection, so smooth Levi factor maps and
smoothness of $\sigma$ give the Levi compact restriction with that
same coefficient.

Suppose now that the compact realizations of the ambient and Levi
principal series are given by restriction of their equivariant
functions. Apply the preceding corollary with the Levi principal
series as coefficient and then invert the ambient restriction.
Writing $u\colon K\to G$ for the compact inclusion, the resulting
isomorphism $E$ satisfies $(Ev)(u(k))=v(k)(1)$ for every $k\in K$.
In particular, the ambient and Levi smooth factorizations and the
smooth inducing actions in the preceding proposition suffice to
construct $E$ for these subgroup inclusions.

**Proposition.** Let $F$ be a smooth compact-finite induced
representation with its differentiated ambient Lie action $d_G$.
Let $e\colon W\to F$ be an isomorphism of compact representations,
where each vector of $W$ lies in a finite-dimensional smooth compact
subrepresentation. The action $A(X)=e^{-1}d_G(X)e$ is covariant for
the adjoint action and has the differentiated compact action of $W$
on compact tangent directions.

**Proof.** Conjugation preserves the Lie bracket, and covariance
follows by applying $e$ and using covariance on $F$. For a vector
$w\in W$, choose a finite-dimensional smooth compact
subrepresentation containing $w$. Its inclusion composed with $e$
intertwines its orbit derivative with $d_G$ on compact tangent
directions. This identifies $A$ on those directions with the compact
differential of $W$. $\square$

**Proposition.** Let $G$ be a real Lie group and let $B,P,L,K$ be
subgroups with $B,L\subseteq P$ and $P\cap K\subseteq L$. Suppose
$L$ has a smooth inclusion into $G$ and $B\cap L$ and $L\cap K$ have
immersed manifold structures with the subgroup topologies. If smooth
maps $b,k\colon G\to G$ satisfy $g=b(g)k(g)$, with $b(g)\in B$ and
$k(g)\in K$ for every $g\in G$, then their restrictions are smooth
factor maps $L\to B\cap L$ and $L\to L\cap K$.

**Proof.** For $l\in L$, the identity $k(l)=b(l)^{-1}l$ implies
$k(l)\in P\cap K\subseteq L$. The identity $b(l)=lk(l)^{-1}$ then
implies $b(l)\in B\cap L$. Both restrictions are continuous into the
subgroup topologies. Their compositions with the given immersions
into $G$ are smooth. An immersion is locally a coordinate inclusion,
so a continuous map whose composition with an immersion is smooth
is itself smooth. $\square$

**Corollary.** Under $B\subseteq P$ and $P\cap K\subseteq L$,
inclusion identifies $(B\cap L)\cap(L\cap K)$ with $B\cap K$.
For any surjective homomorphism $q\colon N\to R$ of inducing groups
with a map $R\to K$ and coefficient $\sigma$ on $R$, the smooth
locally finite compact inductions from $\sigma$ and $\sigma\circ q$
are isomorphic by the identity on functions.

**Proof.** An element of $B\cap K$ lies in $P\cap K$ and hence in
$L$. This gives the inverse of inclusion. For the second assertion,
surjectivity of $q$ makes the two equivariance conditions on a function
on $K$ equivalent. The right translation actions coincide under
this identification and therefore have the same smooth locally finite
parts. $\square$

**Proposition.** In the Levi comparison above, suppose that $j$, $p$,
and $\chi$ are smooth. Let $K_L\subset L$ be a subgroup with $L=DK_L$,
and let $s_K\colon K_L\to P$ satisfy $p(s_K(k))=k$ and
$\chi(s_K(k))=1$ for all $k\in K_L$. Suppose that $f$ is a smooth
function in the single induction and $w$ is a smooth function
induced from $\sigma$ to $L$, with $f(j(s_K(k)))=w(k)$ on $K_L$.
For every $Y\in\operatorname{Lie}(P)$ and $k\in K_L$, the two
differentiated actions satisfy
$$
(d\pi_G(dj(Y))f)(j(s_K(k)))
=(d\pi_L(dp(Y))w)(k)+d\chi(Y)w(k),
$$
where $d\pi_G$ and $d\pi_L$ denote differentiation of right
translation.

**Proof.** By the algebraic comparison, write $f$ as the image of
$F$. The identity on $K_L$ and triviality of $\chi\circ s_K$ give
$F(1)(k)=w(k)$ for all $k\in K_L$. Both functions are $D$-equivariant,
so $L=DK_L$ gives $F(1)=w$. Hence $f(j(x))=\chi(x)w(p(x))$ for
every $x\in P$. Fix $k\in K_L$. Substitute $x=s_K(k)y$, use
$\chi(s_K(k))=1$, and differentiate with respect to $y$ at the identity
in the direction $Y$. The chain rule identifies the derivatives of the
two right translates, and the scalar product rule gives the displayed
formula. Thus the differentiated principal series agrees at each such
point with the
[[node:unitary_shimura.normalized_parabolic_inducing_action|normalized inducing Lie action]]
on the Levi coefficient. Taking $k=1$ gives the identity evaluation.
$\square$

**Corollary.** With the same hypotheses, let $w'$ be a Levi
inducing function whose restriction to the compact Levi subgroup
agrees with that of $d\pi_G(dj(Y))f$ along $j\circ s_K$.
Then $w'=d\pi_L(dp(Y))w+d\chi(Y)w$ as a function on $L$.

**Proof.** The preceding identity gives equality on the compact
Levi subgroup. Both sides are $D$-equivariant. The factorization
$L=DK_L$ extends the equality to every point of $L$. $\square$

Under the hypotheses of the preceding corollary, let $E$ be a compact
comparison satisfying $(Ev)(u(k))=v(k)(1)$ for all $v$ and $k$.
Suppose the Lie action $A$ on the iterated compact realization is
intertwined by $E$ with the original differentiated ambient action.
Write $a\colon K_L\to K$ for compact inclusion, so
$u(a(k))=j(s_K(k))$. Compact equivariance gives
$v(a(k))=\pi_L(k)v(1)$, where $\pi_L$ acts by right translation on the
Levi coefficient. Hence $(Ev)(j(s_K(k)))=v(1)(k)$, and the same
identity holds for $A(dj(Y))v$ in place of $v$. The corollary yields
$$
(A(dj(Y))v)(1)=d\pi_L(dp(Y))v(1)+d\chi(Y)v(1)
$$
as an identity of Levi inducing functions.

Conjugating the differentiated ambient action by $E$ constructs
an action $A$ satisfying the intertwining hypothesis. The
transport proposition proves compact covariance and agreement
with the compact differential. Thus the compact comparison
with its pointwise identity supplies all three compatibility
conditions on the transported action.

**Proposition.** In the ordered cocharacter realization of a dominant
imaginary parameter, suppose that the tangent image of the original
Borel radical contains the positive root spaces for the chosen base.
Then the kernel of the original real Levi retraction lies in the
real points of that radical.

**Proof.** The real points in the kernel are the images of the real
points of the specialization equalizer. Its tangent image is the sum
of the root spaces whose coroots have strictly positive imaginary
value. Dominance implies that every such root is positive. The
tangent image of the kernel therefore lies in the tangent image of
the Borel radical. Each point of the real specialization kernel is
an exponential, because it is smooth and unipotent. Naturality of
the exponential gives the inclusion of the real kernel in the real
radical. $\square$

**Proposition.** Let $q\colon\widetilde G\to G$ be a topological
central double covering of Hausdorff groups. Suppose that
$r\colon P\to L$ and $\widetilde r\colon q^{-1}(P)\to q^{-1}(L)$
are compatible continuous Levi retractions for $L\subset P\subset G$.
Then $q$ restricts to a homeomorphism from $\ker\widetilde r$ to
$\ker r$.

**Proof.** If $\widetilde x\in\ker\widetilde r$ and $q(\widetilde x)=1$,
then $\widetilde x$ belongs to $q^{-1}(L)$ and is fixed by the
retraction, so $\widetilde x=1$. If $x\in\ker r$, take a lift
$\widetilde x\in q^{-1}(P)$. Compatibility gives
$q(\widetilde r(\widetilde x))=1$, so
$\widetilde x\,\widetilde r(\widetilde x)^{-1}$ belongs to
$\ker\widetilde r$ and projects to $x$. The restricted covering map
over $P$ is proper. The lifted kernel is closed in $q^{-1}(P)$,
and hence its projection into $\ker r$ is a continuous closed
bijection. $\square$

**Proposition.** Suppose $B,L\subseteq P$ and $P\cap K\subseteq L$
for Lie subgroups of a finite-dimensional real Lie group $G$.
If smooth maps $b\colon G\to B$ and $k\colon G\to K$ satisfy
$b(g)k(g)=g$, they restrict to smooth product factors with values in
$B\cap L$ and $L\cap K$ on $L$, provided both inherited intersection
inclusions are smooth with injective differential everywhere.

**Proof.** For $l\in L$, one has $k(l)=b(l)^{-1}l\in P\cap K\subseteq L$.
Then $b(l)=lk(l)^{-1}\in B\cap L$. The restrictions are continuous
for the inherited topologies. Composing each restriction with the
corresponding smooth inclusion recovers the original smooth factor
on $L$. Cancellation of a smooth map with injective differential
proves smoothness at each point. $\square$

For a finite product with inducing and compact subgroups
$\prod_i B_i$ and $\prod_i K_i$, their intersection is
$\prod_i (B_i\cap K_i)$. Indeed, two such subgroup elements
have the same image precisely when they agree in every factor.
Under smooth factorization of the product and smoothness of the
inducing action, the compact restriction isomorphism therefore uses
the product of the original Cartan intersection maps.

**Proposition.** Let $B$ and $L$ be subgroups of a topological group
$G$. Suppose $L$ and $B\cap L$ have inherited finite-dimensional
real Lie group structures. The subgroup $\{l\in L:l\in B\}$ of $L$
has a Lie group structure for which its canonical isomorphism
to $B\cap L$ and its inclusion into $L$ are smooth. The inverse
isomorphism is also smooth.

**Proof.** The canonical isomorphism is a homeomorphism for the
inherited topologies. Transport the Lie charts along it. The
inclusion into $L$ is a continuous homomorphism of finite-dimensional
real Lie groups and hence is smooth. $\square$

**Proposition.** Let $B$, $P$, $L$, and $K$ be subgroups of a Hausdorff
real Lie group $G$, with $B,L\subseteq P$, $P\cap K\subseteq L$,
$L$ closed, and $K$ compact. Suppose the inducing, Levi, and compact
subgroups have the compatible immersed Lie structures in the
preceding comparison. Set $B_L=B\cap L$ and $K_L=L\cap K$ as
subgroups of $L$. Suppose the original smooth factors satisfy
$g=b(g)k(g)$, and the continuous retraction $m:B\to B\cap K$ satisfies
$m(b(g))=1$. Suppose $B\cap K$ is finite and the smooth vector
character $\ell$ of $B$ vanishes on $B\cap K$.
Then these factors, the retraction, and the vector character
restrict to $L$, $B_L$, and $K_L$ with the same identities.

**Proof.** For $l\in L$, the factor $k(l)=b(l)^{-1}l$ lies in
$P\cap K\subseteq L$, so $b(l)$ also lies in $L$. The embedded
intersection structures give smoothness of the restricted factors.
Since $B\cap K\subseteq P\cap K\subseteq L$, inclusion gives an
isomorphism $B_L\cap K_L\simeq B\cap K$. Composing the restriction
of $m$ with the inverse isomorphism gives the Levi retraction.
Its evaluation on $b(l)$ is the identity. The logarithmic character
is the composition of $\ell$ with the inducing inclusion, so it
is smooth and vanishes on $B_L\cap K_L$. $\square$

**Proposition.** In this situation, suppose the continuous parabolic
retraction $r:P\to L$ has connected kernel contained in $B$, and
suppose $\ker m$ is contractible. Then the kernel of the Levi
Cartan retraction is contractible, simply connected, and locally
path connected.

**Proof.** On the connected subgroup $\ker r$, the continuous
map $m$ takes values in the discrete group $B\cap K$, so it is
constant with value $1$. For $b\in B$, the element $b\,r(b)^{-1}$
lies in $\ker r$. Therefore $r(b)$ lies in $B_L$ and has the
same finite Cartan value as $b$. Thus $r$ restricts to a continuous
retraction from $\ker m$ onto the Levi kernel. Composing a
contraction of $\ker m$ with the inclusion and retraction gives a
contraction of the Levi kernel. The kernel is open in the Levi
Borel because the finite Cartan is discrete, giving local path
connectedness. $\square$

Suppose the smooth restriction equivalence is given by restriction
along $u\colon K\to G$. For a compact representation $\mu$ and a
Cartan intertwiner $a$, compact Frobenius reciprocity gives the orbit
function $k\mapsto a(\mu(k)v)$ for each coefficient vector $v$.
Its inverse image under restriction takes the value $a(v)$ at the
identity of $G$, because $u(1)=1$.

For the Borel in the identity component of a factor, the inclusion
into the original Borel is a local diffeomorphism in the restricted
charts. Its differential is an isomorphism. Composing with the original
Borel differential preserves its range, including the Cartan and
positive root spaces. The chain rule preserves the logarithmic
differential formula on the inverse image of the Cartan. The inducing
kernel in the connected factor is connected and the Cartan
retraction has finite range, so the restricted Borel has finitely
many components.
