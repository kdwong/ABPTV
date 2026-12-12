---
id: unitary_shimura.normalized_parabolic_inducing_action
title: The Normalized Inducing Action from a Levi Subgroup
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.harish_chandra_modules
  - unitary_shimura.algebraic_imaginary_centralizer
  - unitary_shimura.cocharacter_conjugation
  - unitary_shimura.parabolic_compact_differential
  - unitary_shimura.simply_connected_subgroup_lift
  - unitary_shimura.covering_subgroups
  - unitary_shimura.linear_pseudospherical_criteria
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.HalfModularCharacter
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicCompactCompatibility
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringParabolicRetraction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringModularCharacter
  declarations:
    - Langlands.RealCoveringGroups.halfModularCharacter
    - Langlands.RealCoveringGroups.halfModularCharacter_coe
    - Langlands.RealCoveringGroups.continuous_halfModularCharacter
    - Langlands.RealCoveringGroups.halfModularCharacter_eq_one_of_compact
    - Langlands.RealCoveringGroups.contMDiff_halfModularCharacter
    - Langlands.RealCoveringGroups.IsHarishChandraModule.smoothLocallyFiniteDifferential_eq
    - Langlands.RealCoveringGroups.exists_coveringLeviRetraction
    - Langlands.RealCoveringGroups.exists_coveringLeviRetraction_of_cocharacterFiltration
    - Langlands.RealCoveringGroups.modularCharacter_apply_of_proper_surjective
    - Langlands.RealCoveringGroups.halfModularCharacter_comp_doubleCover
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Normalized parabolic induction in equations (8.2)(a) and (8.3)(a)
---

# The Normalized Inducing Action from a Levi Subgroup

**Auxiliary analytic results.** The reference edition also formalizes the supplementary analytic statements on this page. Their hypotheses and original proofs are recorded in the [reference exposition](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/normalized_parabolic_inducing_action.md) and the [list of supplementary declarations](../../../../../reduction/verification/proposition-8-1/supplementary-results.json). The metadata above lists the declarations retained in the compact edition.


**Supplementary results.** The reference edition also derives the contraction of the real specialization kernel and the triviality of continuous characters on that kernel. Their original proofs are identified in the [reference edition](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/normalized_parabolic_inducing_action.md).


For a locally compact Hausdorff group $P$ with left Haar measure $\mu$, define the modular character
by $(R_p)_*\mu=\Delta_P(p)\mu$, where $R_p$ is right translation. Write $\chi_P=\sqrt{\Delta_P}$ for
its positive square root and $\mathfrak p_{\mathbb C}=\mathbb C\otimes_{\mathbb
R}\operatorname{Lie}(P)$ when $P$ is a real Lie group.

**Lemma.** On a second-countable finite-dimensional real Lie group, $\chi_P$ is smooth and trivial
on compact subgroups. For any continuous proper surjective homomorphism $q:\widetilde P\to P$ of
locally compact Hausdorff groups with second-countable source, $\Delta_{\widetilde P}=\Delta_P\circ
q$ and $\chi_{\widetilde P}=\chi_P\circ q$. In particular these identities hold for a double cover.

**Proof.** The positive square root of the modular character is a continuous homomorphism, hence
smooth in the Lie group case. The only compact subgroup of $\mathbb R_{>0}$ is $\{1\}$. For left
Haar measure $\widetilde\mu$ on $\widetilde P$, properness gives local finiteness of
$q_*\widetilde\mu$, and surjectivity gives left invariance and full support. Since $qR_x=R_{q(x)}q$,
translation scales this Haar measure by $\Delta_{\widetilde P}(x)$. Uniqueness of the factor gives
both identities. Finite covering homomorphisms are proper. $\square$

**Proposition.** Let $p:P\to L$, $j:C\to P$, $i:C\to M$, and $k:M\to L$ be smooth homomorphisms of
finite-dimensional real Lie groups with $pj=ki$ and $M$ compact. Let $(\sigma,\rho)$ be the Lie
algebra and compact actions of a Harish–Chandra $(\mathfrak l_{\mathbb C},M)$-module on $V$, with
$M$ acting on $\mathfrak l_{\mathbb C}$ through $k$. For every smooth character $\chi:P\to\mathbb
C^\times$ trivial on $j(C)$, put $\rho_C=\rho\circ i$. Complex linear extension of
$$
\delta(Y)=\sigma(dp(Y))+d\chi(Y)\operatorname{id}_V,\qquad Y\in\mathfrak p,
$$
gives a Lie algebra action satisfying
$$
\delta(dj(Z))=d\rho_C(Z),\qquad
\delta(\operatorname{Ad}(j(c))Y)=\rho_C(c)\delta(Y)\rho_C(c)^{-1}
$$
for $Z\in\mathfrak c$ and $c\in C$. Here $d\chi$ uses $T_1\mathbb C^\times=\mathbb C$, and $d\rho_C$
is taken on finite-dimensional smooth invariant subspaces. An intertwiner of Levi Lie actions
intertwines their normalized actions for common $p,\chi$.

**Proof.** The scalar $d\chi$ kills brackets and is conjugation invariant. Since $d\chi\circ dj=0$
and $dp\circ dj=dk\circ di$, the two identities follow from the differential and covariance
identities of the Levi module. The scalar summand commutes with every complex-linear intertwiner.
$\square$

**Corollary.** Let $P,K\subset G$ satisfy the Lie subgroup and tangent spanning hypotheses of the
[[node:unitary_shimura.parabolic_compact_differential|compact realization theorem]]. Suppose $G$
admits a smooth homomorphism to the units of a real Banach algebra with injective differential, $P$
is locally compact and second countable, and $C=P\cap K$ is compact. For the homomorphisms of the
proposition, smooth locally finite $\rho_C$-equivariant functions on $K$ carry a $\mathfrak
g_{\mathbb C}$-action compatible with right translation by $K$. It agrees with differentiated
translation on $\mathfrak k$, and for $Y\in\mathfrak p$ its value at the identity is $\delta(Y)f(1)$
with $\chi=\chi_P$.

**Proof.** The lemma gives $\chi_P|_C=1$. The proposition supplies the two identities required by
the compact realization theorem. $\square$

**Lemma.** Let $U$ be the kernel of block-diagonal specialization in the cocharacter filtration of
an affine real group in a faithful closed matrix representation with weights $m_i$. Then $U(\mathbb
R)$ is contractible. Every continuous homomorphism from the real filtration group to a Hausdorff
abelian topological group is trivial on $U(\mathbb R)$.

**Proof.** The [[node:unitary_shimura.cocharacter_conjugation|extended cocharacter action]] has
matrix entries $(\tau_tu)_{ij}=t^{\max(m_i-m_j,0)}u_{ij}$, with $\tau_1u=u$ and $\tau_0u=1$. It is
jointly continuous and contracts $U(\mathbb R)$. For $t\ne0$ it is conjugation by the cocharacter
value at $t$, so every abelian character has the same value on $\tau_tu$ and $u$. Continuity at
$t=0$ gives the assertion. $\square$

**Proposition.** Let $r:P\to L$ be a continuous homomorphic retraction onto a subgroup. If $N=\ker
r$ is simply connected and locally path connected, then every covering homomorphism $q:\widetilde
P\to P$ with kernel of order two admits a continuous homomorphic retraction $\widetilde r:\widetilde
P\to q^{-1}(L)$ satisfying $q\widetilde r=rq$.

**Proof.** Let $s:N\to\widetilde P$ be the
[[node:unitary_shimura.simply_connected_subgroup_lift|unique identity-preserving covering section]].
Uniqueness under conjugation makes $s(N)$ normal, and $s(N)\cap q^{-1}(L)=\{1\}$. For
$x\in\widetilde P$ put $u=r(qx)^{-1}qx$. Then $u\in N$ and $xs(u)^{-1}\in q^{-1}(L)$. The resulting
semidirect product projection $x\mapsto xs(u)^{-1}$ is continuous and has the required composite.
$\square$

**Corollary.** Suppose $\mathbf P$ is a cocharacter filtration subgroup of an affine real group
locally of finite type and block specialization factors as $\mathbf P\xrightarrow{p}\mathbf
L\xrightarrow{s}\mathbf P$ with $ps=\operatorname{id}_{\mathbf L}$ and $s$ the closed Levi
inclusion. On the images $P,L$ of the real points the induced retraction lifts to the full inverse
image of $L$ under every double cover of $P$, including a restricted ambient cover.

**Proof.** The closed immersions identify the real points homeomorphically with their images. The
projection kernel is identified with the real specialization kernel, which is contractible by the
lemma and locally path connected by the [real projection kernel
theorem](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/FiltrationKernelTopology.lean#L122).
Apply the proposition. $\square$

**Corollary.** In a smooth ambient group with compact Cartan fixed group $K$ and stable split torus,
take the filtration for a vector $H$ in the torus tangent image and $L=Z_G(\exp H)(\mathbb R)$. Then
$P\cap K=L\cap K$, also after taking inverse images under a double cover. Both retractions restrict
to the inclusions on these intersections. For a dominant imaginary parameter, if the original Borel
radical contains the positive root spaces in its tangent image, the real projection kernel lies in
the Borel radical.

**Proof.** The [[node:unitary_shimura.algebraic_imaginary_centralizer|ordered cocharacter]] has the
same centralizer as $\exp H$. Its opposite filtrations intersect in $L$, so every fixed point in $P$
belongs to $L$. The retractions fix their Levi subgroups, and the restrictions are smooth whenever
the intersections carry the indicated Lie group structures, by automatic smoothness. The roots in
the specialization kernel pair strictly positively with the dominant imaginary parameter and hence
are positive roots. Its real points are exponentials of its tangent algebra by the
[[node:unitary_shimura.cocharacter_conjugation|exponential coordinates]], which gives the last
inclusion. $\square$

The original construction and its compatibility on the compact intersection are recorded in the reference edition. [Normalized inducing action](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedParabolicInducingAction.lean) · [Compact compatibility](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedParabolicCompactCompatibility.lean#L76).

The reference edition records the separate assertions. [nonempty_homeomorph_originalParabolicRetraction_kernel](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalParabolicLeviRetractions.lean#L35) · [originalLeviProjectionKernel_topology_and_le_borel](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalLeviProjectionKernel.lean#L32).
