---
id: unitary_shimura.smooth_cover_product_factors
title: Smooth product factors on a covering group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.simply_connected_subgroup_lift
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCoverProductFactors
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplementarySubgroups
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupLieStructure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedLieStructure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaTangent
  declarations:
  - Langlands.RealCoveringGroups.exists_smooth_cover_product_factors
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

**Proposition.** Let $\mathfrak g$ be a finite-dimensional semisimple real
Lie algebra with a split Cartan subalgebra $\mathfrak a$. Let $\theta$ be
an involution of $\mathfrak g$ acting by $-1$ on $\mathfrak a$. For
$H\in\mathfrak a$ such that $\alpha(H)\ne 0$ for every root $\alpha$, let
$\mathfrak n_H$ be the sum of the root spaces with $\alpha(H)>0$.
Then $\mathfrak a+\mathfrak n_H$ and $\mathfrak g^\theta$ are complementary
real vector subspaces of $\mathfrak g$.

**Proof.** The involution carries the root space of $\alpha$ to the
root space of $-\alpha$. Hence a fixed element of $\mathfrak a+\mathfrak n_H$
has zero component in each positive root space by uniqueness of the root
decomposition. It therefore lies in $\mathfrak a$, where the involution
acts by $-1$, so it vanishes. For any $x$ in a negative root space, the
identity $x=-\theta x+(x+\theta x)$ expresses $x$ as the sum of a positive
root vector and a fixed vector. Since the Cartan and all root spaces span
$\mathfrak g$, the two subspaces have sum $\mathfrak g$. $\square$
