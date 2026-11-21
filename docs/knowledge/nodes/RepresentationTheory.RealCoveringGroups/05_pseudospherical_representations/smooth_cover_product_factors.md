---
id: unitary_shimura.smooth_cover_product_factors
title: Smooth product factors on a covering group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.central_double_cover_definition
- unitary_shimura.simply_connected_subgroup_lift
- unitary_shimura.cartan_fixed_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCoverProductFactors
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplementarySubgroups
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedLieStructure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaTangent
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaInclusionDifferentials
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedSubgroupDifferential
  declarations:
  - Langlands.RealCoveringGroups.contMDiff_of_comp_localDiffeomorph
  - Langlands.RealCoveringGroups.exists_smooth_coverLift_of_doubleCoverPullback_section
  - Langlands.RealCoveringGroups.exists_smooth_coverLift_of_doubleCoverPullback_equiv
  - Langlands.RealCoveringGroups.exists_smooth_product_factors_of_lift
  - Langlands.RealCoveringGroups.exists_smooth_cover_product_factors
  - Langlands.RealCoveringGroups.exists_smooth_product_factors_of_simplyConnected_positive
  - Langlands.RealCoveringGroups.exists_continuous_cover_lift_of_simplyConnected_factors
  - Langlands.RealCoveringGroups.preconnectedSpace_preimage_of_simplyConnected_factors
  - Langlands.RealCoveringGroups.bijective_subgroup_mul_of_mem_nhds_one_of_meets_components
  - Langlands.RealCoveringGroups.exists_diffeomorph_subgroup_mul_of_localDiffeomorphAt_of_meets_components
  - Langlands.RealCoveringGroups.exists_diffeomorph_subgroup_mul_of_tangent_sum_of_meets_components
  - Langlands.RealCoveringGroups.bijective_subgroup_mul_of_mem_nhds_one
  - Langlands.RealCoveringGroups.exists_diffeomorph_subgroup_mul_of_localDiffeomorphAt
  - Langlands.RealCoveringGroups.exists_diffeomorph_subgroup_mul_of_tangent_sum
  - Langlands.RealCoveringGroups.openSubgroupChartedSpace
  - Langlands.RealCoveringGroups.openSubgroupLieGroup
  - Langlands.RealCoveringGroups.embeddedImage_subtype_mfderiv_range
  - Langlands.RealCoveringGroups.subgroupSchemeIdentityComponent
  - Langlands.RealCoveringGroups.exists_lieGroup_subgroupSchemeIdentityComponent
  - Langlands.RealCoveringGroups.isCompl_cartan_sup_positiveRootSpaces_fixed
  - Langlands.RealCoveringGroups.mem_rootSpace_neg_of_cartan_neg
  - Langlands.RealCoveringGroups.isCompl_cartan_sup_positiveRootSpaces_fixed_of_involutive
  - Langlands.RealCoveringGroups.bijective_tangent_sum_cartanFixedSubgroup
  - Langlands.RealCoveringGroups.smooth_range_subtype_and_mfderiv_range
verification:
  alignment: pending
---

# Smooth product factors on a covering group

**Theorem.** Let \(p:\widetilde G\to G\) be a smooth homomorphism of
real Lie groups giving a central double cover. Let \(B,K\leq G\) have
real manifold structures, and suppose that the restricted projections
\(p^{-1}(B)\to B\) and \(p^{-1}(K)\to K\) are local diffeomorphisms.
Suppose there are smooth maps \(b:G\to B\) and \(k:G\to K\) satisfying
\(g=b(g)k(g)\). If \(b\circ p\), viewed as a map into \(G\), has a
continuous lift \(\ell:\widetilde G\to\widetilde G\), then there are
smooth factor maps into \(p^{-1}(B)\) and \(p^{-1}(K)\).

**Proof.** The factors of \(x\in\widetilde G\) are
\(\ell(x)\) and \(\ell(x)^{-1}x\), with projections \(b(p(x))\) and
\(k(p(x))\), respectively. Both factors are continuous and their
compositions with the restricted projections are smooth. Local
inverses to those projections give smoothness of the factors.
\(\square\)

The same proof holds for any smooth homomorphism with the two
specified local diffeomorphisms on subgroup inverse images. If the
homomorphism is a covering and the map $b$ takes its values in a
simply connected, locally path-connected subgroup $U$, restriction
of the covering to $U$ has a continuous section preserving the
identity. Composing it with $b$ and the projection gives the
required lift. This applies to the restricted projection on the
identity component of a pullback, including the split case.

**Lemma.** Suppose \(p\) is a covering map and \(b(g)=a(g)n(g)\), where
\(a:G\to A\) and \(n:G\to N\) are continuous maps into simply connected,
locally path-connected subgroups of \(G\). Then \(b\circ p\) has a
continuous lift.

**Proof.** Let \(s_A\) and \(s_N\) be the canonical continuous sections
over \(A\) and \(N\). The product \(s_A(a(p(x)))s_N(n(p(x)))\) is
the desired lift. \(\square\)

**Corollary.** Let \(p:\widetilde G\to G\) be a central double covering
homomorphism of topological groups, with \(\widetilde G\) connected. Let
\(A,N,K\leq G\), with \(A\) and \(N\) simply connected and locally
path-connected. Suppose that \(a:G\to A\) and \(n:G\to N\) are continuous
and that \(k:G\to K\) satisfies \(g=a(g)n(g)k(g)\) for every \(g\in G\).
If \(a(g)=1=n(g)\) for every \(g\in K\), then \(p^{-1}(K)\) is connected.

**Proof.** Let \(\ell(x)=s_A(a(p(x)))s_N(n(p(x)))\). The map
\(x\mapsto\ell(x)^{-1}x\) is continuous and has image in \(p^{-1}(K)\)
because its projection is \(k(p(x))\). On \(p^{-1}(K)\) the map is the
identity, since both sections preserve the identity. The inverse image
\(p^{-1}(K)\) is therefore a continuous image of the connected space
\(\widetilde G\). \(\square\)

**Proposition.** Let $G$ be a real Lie group and let $S,K\leq G$
be Lie subgroups with smooth inclusions. Suppose that $S$ is closed,
that $K$ is compact and meets every connected component of $G$, and
that $S\cap K=\{1\}$. If $SK$ contains a
neighborhood of $1$, then multiplication $S\times K\to G$ is bijective.
If multiplication is a local diffeomorphism at $(1,1)$, then it is a
global diffeomorphism. For Lie groups modeled on Banach spaces, with
$S$ and $K$ without boundary, it suffices that the sum of the inclusion
differentials at the identities be a linear bijection.

**Proof.** The product $SK$ is closed because $S$ is closed and $K$ is
compact. If $U\subseteq SK$ is an open neighborhood of $1$, then $sUk$
is an open neighborhood of $sk$ contained in $SK$ for every $(s,k)\in
S\times K$. Thus $SK$ is also open. Since $K\subseteq SK$ meets every
connected component, the intersection of $SK$ with each connected
component is nonempty, open, and closed in that component. Hence $SK=G$.
If $sk=s'k'$, then $(s')^{-1}s=k'k^{-1}$ belongs to $S\cap K$, so the
two factorizations agree. A local inverse at $(1,1)$ translates to a local
inverse at each $(s,k)$, since multiplication intertwines left
translation by $s$ and right translation by $k$. These local inverses
are the restrictions of the unique global inverse. Finally, the derivative
at $(1,1)$ is the sum of the inclusion differentials. A bijective
continuous linear map between Banach spaces has continuous inverse,
so the inverse function theorem applies. $\square$

**Corollary.** If $G$ is connected, the preceding proposition applies
to every compact Lie subgroup $K$ satisfying its other hypotheses.

**Lemma.** An open subgroup of a Lie group is a Lie group with the
restricted atlas. If an injective smooth homomorphism of Lie groups is
a topological embedding, endow its image with the atlas transported
from its domain. Then the inclusion of the image and the original
homomorphism have the same differential image at the identity.

**Proof.** Multiplication and inversion on the open subgroup are
restrictions of the smooth group operations. For the second assertion,
the homomorphism is the composite of the diffeomorphism onto its image
and the inclusion. The differential of the diffeomorphism is bijective,
so the two differential images coincide. $\square$

**Proposition.** Let $\mathbf P\subseteq\mathbf G$ be a smooth closed
subgroup scheme of a smooth affine algebraic group over $\mathbb R$.
Let $S\leq\mathbf G(\mathbb R)$ be the image of the identity component
of $\mathbf P(\mathbb R)$ under the inclusion. Then $S$ is closed and
has an embedded Lie structure for which the differential of inclusion
has the same image as the differential of
$\mathbf P(\mathbb R)\to\mathbf G(\mathbb R)$ at the identity.

**Proof.** The identity component is closed in $\mathbf P(\mathbb R)$
and is open because $\mathbf P(\mathbb R)$ is a manifold. Its inclusion
into $\mathbf P(\mathbb R)$ is a local diffeomorphism. The real points
of the scheme inclusion give a smooth closed embedding with injective
differential. Restriction to the identity component is again a closed
embedding with injective differential. Transport the restricted atlas
to $S$ and apply the preceding lemma. The chain rule and the bijectivity
of the differential of the open inclusion give the required equality
of images. $\square$

**Definition.** Let \(\mathfrak g\) be a finite-dimensional real Lie
algebra and let \(\mathfrak a\) be a Cartan subalgebra. For a map
\(\chi:\mathfrak a\to\mathbb R\), its **generalized weight space**
in the adjoint representation is
\[
\mathfrak g_\chi
=\{x\in\mathfrak g:\text{ for every }h\in\mathfrak a
\text{ there exists }n\geq0\text{ such that }
(\operatorname{ad}h-\chi(h)\operatorname{id})^n x=0\}.
\]
Write
\[
\Phi=\{\chi:\mathfrak a\to\mathbb R:
\chi\ne0,\ \mathfrak g_\chi\ne\{0\}\}.
\]

**Lemma (opposite generalized weight spaces).** With this notation,
let \(\theta\) be a real Lie algebra automorphism satisfying
\(\theta(h)=-h\) for every \(h\in\mathfrak a\). For every map
\(\chi:\mathfrak a\to\mathbb R\), one has
\(\theta(\mathfrak g_\chi)\subseteq\mathfrak g_{-\chi}\).

**Proof.** Fix \(h\in\mathfrak a\), and put
\[
A_h=\operatorname{ad}h-\chi(h)\operatorname{id},
\qquad B_h=\operatorname{ad}h+\chi(h)\operatorname{id}.
\]
Preservation of the bracket and the equality \(\theta(h)=-h\)
give \(B_h\theta=-\theta A_h\). Induction on \(n\) gives
\(B_h^n\theta=(-1)^n\theta A_h^n\) for every \(n\geq0\).
If \(x\in\mathfrak g_\chi\), choose \(n\) with \(A_h^n x=0\).
Then \(B_h^n\theta(x)=0\). This holds for every
\(h\in\mathfrak a\), so \(\theta(x)\in\mathfrak g_{-\chi}\).
\(\square\)

**Theorem (the tangent complement).** Let \(\mathfrak g\) be a
finite-dimensional real Lie algebra, and let \(\mathfrak a\) be a
Cartan subalgebra such that \(\operatorname{ad}h\) is triangularizable
over \(\mathbb R\) for every \(h\in\mathfrak a\). Let
\(\theta\) be an involutive real Lie algebra automorphism satisfying
\(\theta(h)=-h\) for every \(h\in\mathfrak a\). Let
\(H\in\mathfrak a\) satisfy \(\chi(H)\ne0\) for every
\(\chi\in\Phi\), and put
\[
\mathfrak n_H=\sum_{\substack{\chi\in\Phi\\\chi(H)>0}}
\mathfrak g_\chi,
\qquad
\mathfrak g^\theta=\{x\in\mathfrak g:\theta(x)=x\}.
\]
Then
\[
\mathfrak g=(\mathfrak a\oplus\mathfrak n_H)
\oplus\mathfrak g^\theta.
\]
No nondegeneracy assumption on the Killing form is required.

**Proof.** The generalized weight decomposition for the adjoint
action of the nilpotent algebra \(\mathfrak a\) is a direct sum,
and its zero generalized weight space is \(\mathfrak a\), since
\(\mathfrak a\) is a Cartan subalgebra. The lemma carries every
positive generalized weight space into the corresponding negative
one. If \(x\in\mathfrak a+\mathfrak n_H\) is fixed by
\(\theta\), its positive generalized weight components must
therefore vanish, by uniqueness of the generalized weight
decomposition. Thus \(x\in\mathfrak a\), so
\(x=\theta(x)=-x\) and \(x=0\).

Every generalized weight space with negative value at \(H\) lies
in the sum of the two asserted subspaces: for a vector \(x\) in
such a space, write
\[
x=-\theta(x)+(x+\theta(x)).
\]
The first summand lies in \(\mathfrak n_H\), and the second is
fixed by \(\theta\). The generalized weight spaces with positive
value at \(H\) lie in \(\mathfrak n_H\), and the zero
generalized weight space is \(\mathfrak a\). The hypothesis on
\(H\) exhausts all remaining generalized weight spaces. Hence
the asserted subspaces span \(\mathfrak g\). This proves the
direct sum decomposition. \(\square\)

**Proposition (the original inclusion differentials).** Let \(G\)
be a finite-dimensional real Lie group, let \(\theta\) be a smooth
involutive automorphism, and put
\(K=\{g\in G:\theta(g)=g\}\). Let \(B\leq G\). Give
\(B\) and \(K\) finite-dimensional real Lie group structures with
their inherited topologies and smooth inclusions \(\iota_B\)
and \(\iota_K\). Put \(\mathfrak g=\operatorname{Lie}(G)\)
and \(d\theta=d\theta_1\). Let \(\mathfrak a\) be a Cartan
subalgebra of \(\mathfrak g\) such that
\(\operatorname{ad}h\) is triangularizable over \(\mathbb R\)
and \(d\theta(h)=-h\) for every \(h\in\mathfrak a\).
Choose \(H\in\mathfrak a\) with \(\chi(H)\ne0\) for every
\(\chi\in\Phi\), and define \(\mathfrak n_H\) as in the
theorem. Suppose that
\[
\operatorname{im}(d\iota_B)=\mathfrak a+\mathfrak n_H.
\]
Then the sum of the original inclusion differentials
\[
\operatorname{Lie}(B)\oplus\operatorname{Lie}(K)
\longrightarrow\mathfrak g,
\qquad (X,Y)\longmapsto d\iota_B(X)+d\iota_K(Y),
\]
is bijective.

**Proof.** The differential of a smooth injective homomorphism of
finite-dimensional real Lie groups is injective. This applies to
both original inclusions. The
[[node:unitary_shimura.cartan_fixed_differential|fixed-subgroup differential theorem]]
gives \(\operatorname{im}(d\iota_K)=\mathfrak g^{d\theta}\).
The differential \(d\theta\) is involutive by the chain rule.
The tangent complement theorem therefore makes the two images
complementary. Their sum is all of \(\mathfrak g\), which gives
surjectivity of the displayed map. If its value at \((X,Y)\)
is zero, then \(d\iota_B(X)=-d\iota_K(Y)\) lies in the
intersection of the two images, which is zero. Injectivity of
both inclusion differentials gives \(X=0=Y\). Thus the displayed
map is also injective. \(\square\)

**Corollary.** Let $\mathfrak g$ be a finite-dimensional semisimple real
Lie algebra with a split Cartan subalgebra $\mathfrak a$. Let $\theta$ be
an involution of $\mathfrak g$ acting by $-1$ on $\mathfrak a$. For
$H\in\mathfrak a$ such that $\alpha(H)\ne 0$ for every root $\alpha$, let
$\mathfrak n_H$ be the sum of the root spaces with $\alpha(H)>0$.
Then $\mathfrak a+\mathfrak n_H$ and $\mathfrak g^\theta$ are complementary
real vector subspaces of $\mathfrak g$.

**Proof.** For a split Cartan subalgebra of a semisimple real Lie algebra,
the adjoint Cartan action is diagonalizable over \(\mathbb R\), and
the nonzero generalized weight spaces are the ordinary root spaces.
The theorem therefore applies. \(\square\)

**Proposition (a prescribed compatible subgroup structure).** Let
\(i:U\to G\) be a smooth homomorphism of finite-dimensional real Lie
groups that is a closed topological embedding. Put \(B=i(U)\), with
the topology induced from \(G\), and give \(B\) any finite-dimensional
real Lie-group structure compatible with that topology. Then the
inclusion \(\iota:B\hookrightarrow G\) is smooth and
\[
\operatorname{im}(d\iota_1)=\operatorname{im}(di_1).
\]

**Proof.** The homomorphism \(i\) induces a multiplicative
homeomorphism \(e:B\to U\). Automatic smoothness of continuous
homomorphisms between finite-dimensional real Lie groups makes
\(e\) and \(e^{-1}\) smooth. Hence \(de_1\) is a linear
isomorphism. The equality \(\iota=i\circ e\) proves smoothness
of \(\iota\), and the chain rule gives
\(d\iota_1=di_1\circ de_1\). Surjectivity of \(de_1\)
proves the asserted equality of images. \(\square\)
