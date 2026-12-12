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
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteTensorProductDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjointDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactTangentGeometry
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactIntersection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicFiltrationGeometry
  declarations:
    - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_tprod
    - Langlands.RealCoveringGroups.contMDiff_lieAdjoint_apply
    - Langlands.RealCoveringGroups.complexifiedGroupAdjoint
    - Langlands.RealCoveringGroups.complexifiedGroupAdjoint_map_lie
    - Langlands.RealCoveringGroups.complexifiedGroupAdjointLieEquiv
    - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_complexifiedGroupAdjoint
    - Langlands.RealCoveringGroups.complexifiedGroupAdjoint_compact_tangent
    - Langlands.RealCoveringGroups.finiteRepresentationDifferential_tprod_tmul
    - Langlands.RealCoveringGroups.finiteRepresentationDifferential_complexifiedGroupAdjoint
    - Langlands.RealCoveringGroups.exists_tangent_inf_of_eq_ambient
    - Langlands.RealCoveringGroups.range_homLieDifferential_inf_eq
    - Langlands.RealCoveringGroups.surjective_parabolicCompactTangentSum_of_le
    - Langlands.RealCoveringGroups.exists_involution_algebraicRealPointCentralizer
    - Langlands.RealCoveringGroups.exists_compactRealForm_algebraicRealPointCentralizer
    - Langlands.RealCoveringGroups.exists_lieGroup_parabolic_compact_intersection
    - Langlands.RealCoveringGroups.borel_le_imaginaryParameterFiltration_of_ranges
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Normalized parabolic induction in equations (8.2)(a) and (8.3)(a)
---

# Differentiation in the Compact Realization of Parabolic Induction

**Auxiliary analytic results.** The reference edition also formalizes the supplementary analytic statements on this page. Their hypotheses and original proofs are recorded in the [reference exposition](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/parabolic_compact_differential.md) and the [list of supplementary declarations](../../../../../reduction/verification/proposition-8-1/supplementary-results.json). The metadata above lists the declarations retained in the compact edition.


**Supplementary results.** The additional analytic assertions on this page are used in independent comparisons of parabolic induction. Their original proofs are identified in the [reference edition](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/parabolic_compact_differential.md).

Let $i:C\to K$ be a smooth homomorphism of real Lie groups. Let $\rho$ be a complex
representation of $C$ on $V$ which is smooth and locally finite, meaning that every vector
lies in a finite-dimensional smooth invariant subspace. Write $W$ for the space of smooth
locally finite vectors in the right translation representation $\pi$ on functions
$f:K\to V$ satisfying $f(i(c)k)=\rho(c)f(k)$. Set $e(f)=f(1)$.
[[node:unitary_shimura.compact_coinduction_exactness|Compact coinduction]].

**Lemma (tangent intersections).** Let $P,K$ and $C=P\cap K$ be finite-dimensional real Lie
subgroups of a real Lie group $G$, with inherited topologies and smooth inclusions. Identify
their Lie algebras with their tangent images in $\mathfrak g=\operatorname{Lie}(G)$. Then
$\mathfrak c=\mathfrak p\cap\mathfrak k$. If $B\subseteq P$ is another such subgroup and
$\mathfrak b+\mathfrak k=\mathfrak g$, then $\mathfrak p+\mathfrak k=\mathfrak g$.

**Proof.** The inclusions into $P,K$ are continuous homomorphisms of Lie groups, hence smooth.
If $X$ belongs to both tangent images, $\exp_G(tX)$ lies in $P$ and $K$ by functoriality of
the exponential. This continuous homomorphism into $C$ is smooth and has derivative $X$.
The same exponential identity gives injectivity of the tangent inclusions. Finally
$\mathfrak b\subseteq\mathfrak p$ gives the sum assertion. $\square$

**Proposition (evaluation on the tangent sum).** Let $a:\mathfrak p\to\mathfrak g$ and
$b:\mathfrak k\to\mathfrak g$ be real-linear maps with spanning images, where
$\mathfrak k=\operatorname{Lie}(K)$. Let $j:\operatorname{Lie}(C)\to\mathfrak p$ be linear.
Suppose every equality $aY=bZ$ has the form $Y=jU$, $Z=di(U)$. For a real-linear
$d:\mathfrak p\to\operatorname{End}_{\mathbb C}(V)$ with $d(jU)=d\rho(U)$, there is a unique
real-linear $D:\mathfrak g\to\operatorname{Hom}_{\mathbb C}(W,V)$ such that
$$
 D(aY)=d(Y)e,\qquad D(bZ)=e\,d\pi(Z).
$$
Suppose further that $a=dp$, $b=du$ for smooth homomorphisms $p:P\to G$, $u:K\to G$, and
$p j_0=u i$ for a homomorphism $j_0:C\to P$. If
$d(\operatorname{Ad}(j_0(c))Y)\rho(c)=\rho(c)d(Y)$, then
$$
 D(\operatorname{Ad}(u(i(c)))X)\pi(i(c))=\rho(c)D(X).
$$
The latter identity extends complex linearly to $\mathfrak g_{\mathbb C}$.

**Proof.** Differentiating $e\pi(i(c))=\rho(c)e$ gives $e\,d\pi(di(U))=d\rho(U)e$. Hence
$(Y,Z)\mapsto d(Y)e+e\,d\pi(Z)$ vanishes on the kernel of $(Y,Z)\mapsto aY+bZ$ and descends
uniquely. For covariance it suffices to test both spanning images. On $aY$ use covariance of
$d$ and equivariance of $e$. On $bZ$ use covariance of $d\pi$ and the same equivariance.
Naturality of the adjoint action identifies the arguments in each case. Pure tensors give
the complex extension. [[node:unitary_shimura.smooth_locally_finite_differential|Differentiation on finite smooth subspaces]]. $\square$

**Proposition (reconstruction and commutators).** Let $(A,\alpha)$ be a finite-dimensional
smooth complex $K$-representation. Suppose $D:A\to\operatorname{Hom}_{\mathbb C}(W,V)$ is
complex linear and $D(\alpha(i(c))X)\pi(i(c))=\rho(c)D(X)$. The formula
$$
 (T(X)f)(k)=D(\alpha(k)X)(\pi(k)f)
$$
defines a complex-linear $T:A\to\operatorname{End}_{\mathbb C}(W)$ satisfying
$\pi(k)T(X)=T(\alpha(k)X)\pi(k)$ and $eT(X)=D(X)$. If
$b:\mathfrak k\to A$ is real linear and intertwines the adjoint action with $\alpha$, and
$D(bZ)=e\,d\pi(Z)$, then $T(bZ)=d\pi(Z)$. If $A$ is also a complex Lie algebra and
$d\alpha(Z)X=[bZ,X]$, then $T([bZ,X])=[T(bZ),T(X)]$.

**Proof.** Choose a finite smooth $K$-subrepresentation $S\subseteq W$ containing $f$.
The bilinear map $(X,w)\mapsto D(X)w$ gives a $C$-intertwiner $A\otimes S\to V$.
Compact Frobenius reciprocity sends it to a $K$-intertwiner into $W$, with exactly the
displayed values. This proves existence and covariance. At $bZ$, the value at $k$ is
$e\,d\pi(\operatorname{Ad}(k)Z)\pi(k)f=(d\pi(Z)f)(k)$. Differentiating the intertwiner
$A\otimes S\to W$ by the tensor product rule gives
$[d\pi(Z),T(X)]=T(d\alpha(Z)X)$, as required. $\square$

**Lemma (the bracket criterion).** Retain the reconstruction and suppose $\alpha(k)$ preserves
the Lie bracket of $A$. Let $a:\mathfrak p_{\mathbb C}\to A$ and
$d:\mathfrak p_{\mathbb C}\to\operatorname{End}_{\mathbb C}(V)$ be Lie homomorphisms
satisfying $D(aY)=d(Y)e$. Let $b:Q\to A$ be complex linear with
$A=a(\mathfrak p_{\mathbb C})+b(Q)$. If $T([bZ,X])=[T(bZ),T(X)]$ for all $Z,X$, then
$T$ is a Lie homomorphism.

**Proof.** Write $H(X,Y)=T([X,Y])-[T(X),T(Y)]$. For two arguments in the image of $a$,
$eH=0$ by the two homomorphism identities. If one argument lies in the image of $b$, the
mixed identity gives $H=0$. By bilinearity $eH(X,Y)=0$ for all arguments. Covariance
now gives $(H(X,Y)f)(k)=eH(\alpha(k)X,\alpha(k)Y)\pi(k)f=0$. $\square$

**Theorem (the parabolic Lie action).** Let $B\subseteq P\subseteq G$, $K\subseteq G$ and
$C=P\cap K$ satisfy the tangent intersection lemma, with
$\mathfrak b+\mathfrak k=\mathfrak g$. Suppose $G$ admits a smooth homomorphism to the units
of a complete normed real algebra with injective differential. Let
$d:\mathfrak p_{\mathbb C}\to\operatorname{End}_{\mathbb C}(V)$ be a Lie action which is
$C$-covariant and agrees on $\mathfrak c$ with $d\rho$. On $W$ there is a
$\mathfrak g_{\mathbb C}$-action covariant for $K$, equal to $d\pi$ on $\mathfrak k$ and
satisfying $eT(Y)=d(Y)e$ on $\mathfrak p$.

**Proof.** For any smooth $u:K\to G$, complexify $\operatorname{Ad}(u(k))$ to obtain
$\alpha(k)$ on $\mathfrak g_{\mathbb C}$. Differentiating conjugation in its second variable
gives smooth dependence on $k$. Functoriality gives the group law, preservation of brackets,
and $\alpha(k)du(Z)=du(\operatorname{Ad}(k)Z)$, identifying real vectors with their complexifications.
Under the stated injectivity hypothesis, differentiation along $\exp_K(tZ)$ gives
$d\alpha(Z)X=[du(Z),X]$, first for real $X$ and then by complex linearity.
For $u:K\hookrightarrow G$ the tangent lemma supplies both the sum and its common directions.
Construct $D$ on that sum and complexify. Reconstruction gives $T$ and its mixed brackets
with $\mathfrak k$, hence with $\mathfrak k_{\mathbb C}$. The bracket criterion proves the
theorem. [[node:unitary_shimura.compact_adjoint_variation|Derivative of the adjoint orbit]]. $\square$

**Corollary (pointwise comparison).** Suppose $eT(aY)=d(Y)e$, $T(bZ)=d\pi(Z)$ and $T$ is
covariant for $\alpha$. Whenever $\alpha(k)X=aY+bZ$ with $X,Y,Z$ real, one has
$$
 (T(X)v)(k)=d(Y)v(k)+(d\pi(Z)\pi(k)v)(1).
$$
For two such realizations with the same $K,\alpha,a,b$ and spanning tangent images, let
$Q:W_1\to W_2$ be a $K$-intertwiner and $F:V_1\to V_2$ a complex-linear map. If
$e_2Q=Fe_1$ and $Fd_1(Y)=d_2(Y)F$ on $\mathfrak p$, then $QT_1(X)=T_2(X)Q$ on
$\mathfrak g_{\mathbb C}$.

**Proof.** Evaluate covariance at the identity to obtain the formula. At the identity
the intertwining relation holds on $a(\mathfrak p)$ by the assumptions on $F$, and on
$b(\mathfrak k)$ by naturality of $d\pi$ under $Q$. Extend by complex linearity and
translate to each $k$. This includes evaluation at the inner identity in induction in stages. $\square$

**Proposition (compact intersection on the real group).** Let $G$ be a smooth affine real
algebraic group with involution $\theta$, $K=G(\mathbb R)^\theta$, and $P\subseteq G(\mathbb R)$
a subgroup. Suppose $P\cap\theta(P)=Z_G(s)(\mathbb R)$, where $\theta(s)=s^{-1}$ and
$Z_G(s)$ is smooth. Then $P\cap K$ has its inherited embedded Lie structure. If $G(\mathbb C)^{\theta\sigma}$ is compact, where $\sigma$ is the conjugation defining $G(\mathbb R)$, the fixed subgroup of the centralizer
on real points is compact. A smooth double cover gives the corresponding smooth embedded
intersection by inverse image.

**Proof.** Centralizing $s$ is equivalent to centralizing $s^{-1}$ on scheme-valued points.
Thus $\theta$ restricts to the centralizer, whose fixed subgroup is smooth in characteristic
zero. Its real points are precisely $P\cap K$, since a fixed point of $P$ also lies in
$\theta(P)$. The closed immersion gives the asserted embedding. In the compact case $Z_G(s)(\mathbb R)^\theta$ is closed in the compact group $G(\mathbb C)^{\theta\sigma}$, which proves the compactness assertion. A covering map is a local diffeomorphism and inverse image preserves intersections.
[[node:unitary_shimura.cartan_fixed_lie_structure|Fixed subgroup comparison]]. $\square$

**Corollary (cocharacter filtrations).** For the filtration subgroup of a cocharacter of a
Cartan-stable split torus, suppose $\theta$ inverts its value $s$ at a real unit greater than
one. The opposite filtration identifies $P\cap\theta(P)$ with $Z_G(s)(\mathbb R)$, and the
diagonal realization gives smoothness of the centralizer. In the dominant chamber the original
geometrically connected Borel lies in the filtration subgroup. If $B$ is a smooth closed Borel
containing a split torus and $s$ is the image of an exponential in that torus, then
$B(\mathbb R)\cap Z_{G(\mathbb R)}(s)$ is an embedded Lie subgroup with injective tangent map.

**Proof.** For the Borel inclusion, all its positive root spaces have nonnegative filtration
weight. The tangent image inclusion therefore implies the algebraic subgroup inclusion.
For the last assertion the split-torus centralizer theorem gives the smooth algebraic
centralizer inside $B$. Its composite closed immersion into $G$ realizes the stated intersection
on real points. [[node:unitary_shimura.opposite_cocharacter_filtrations|Opposite filtrations]]
and [[node:unitary_shimura.cocharacter_conjugation|Algebraic subgroup inclusion]]. $\square$

The reference edition contains the separate proofs [compactCoinducedEvaluation](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ParabolicCompactDifferential.lean#L85), [compactCoinducedEvaluation_differential](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ParabolicCompactDifferential.lean#L104), [existsUnique_parabolicCompactDifferentialAtIdentity](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ParabolicCompactDifferential.lean#L124), [parabolicCompactActionOfEvaluation](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ParabolicCompactAction.lean#L148), [parabolicCompactActionOfEvaluation_apply](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ParabolicCompactAction.lean#L196), [parabolicCompactActionOfEvaluation_compact](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ParabolicCompactAction.lean#L239), [parabolicCompactActionOfEvaluation_covariant](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ParabolicCompactAction.lean#L208).

The original auxiliary statements are recorded in the reference edition. [exists_lieGroup_originalBorel_centralizer_intersection](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalLeviBorelLieStructure.lean#L46).
