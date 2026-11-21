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
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicInducingAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicCompactCompatibility
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedParabolicCompactLieAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicSpecializationKernelContractible
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringParabolicRetraction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringModularCharacter
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicLeviRetractions
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviProjectionKernel
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalExponentialParabolicRetractions
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedCompactLeviRetractionAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactInductionNaturality
  declarations:
    - Langlands.RealCoveringGroups.halfModularCharacter
    - Langlands.RealCoveringGroups.halfModularCharacter_coe
    - Langlands.RealCoveringGroups.continuous_halfModularCharacter
    - Langlands.RealCoveringGroups.halfModularCharacter_eq_one_of_compact
    - Langlands.RealCoveringGroups.contMDiff_halfModularCharacter
    - Langlands.RealCoveringGroups.scalarCharacterLieDifferential
    - Langlands.RealCoveringGroups.scalarCharacterLieDifferential_adjoint
    - Langlands.RealCoveringGroups.scalarCharacterLieDifferential_eq_zero_of_comp_eq_one
    - Langlands.RealCoveringGroups.normalizedParabolicInducingLieAction
    - Langlands.RealCoveringGroups.normalizedParabolicInducingLieAction_real_apply
    - Langlands.RealCoveringGroups.IsHarishChandraModule.smoothLocallyFiniteDifferential_eq
    - Langlands.RealCoveringGroups.normalizedParabolicInducingLieAction_compact_compatibility
    - Langlands.RealCoveringGroups.exists_originalNormalizedParabolicCompactLieAction
    - Langlands.RealCoveringGroups.exists_continuous_specializationKernel_realAction
    - Langlands.RealCoveringGroups.contractibleSpace_specializationKernel_realPoints
    - Langlands.RealCoveringGroups.continuousCharacter_eq_one_on_specializationKernel
    - Langlands.RealCoveringGroups.exists_coveringLeviRetraction
    - Langlands.RealCoveringGroups.exists_coveringLeviRetraction_of_cocharacterFiltration
    - Langlands.RealCoveringGroups.modularCharacter_apply_of_proper_surjective
    - Langlands.RealCoveringGroups.halfModularCharacter_comp_doubleCover
    - Langlands.RealCoveringGroups.exists_originalParabolicLeviRetractions
    - Langlands.RealCoveringGroups.nonempty_homeomorph_originalParabolicRetraction_kernel
    - Langlands.RealCoveringGroups.originalLeviProjectionKernel_topology_and_le_borel
    - Langlands.RealCoveringGroups.cocharacterFiltration_compact_le_levi
    - Langlands.RealCoveringGroups.exists_originalExponentialParabolicLeviRetractions
    - Langlands.RealCoveringGroups.exists_normalizedCompactLieAction_of_leviRetraction
    - Langlands.RealCoveringGroups.normalizedParabolicInducingLieAction_intertwines_real
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Normalized parabolic induction in equations (8.2)(a) and (8.3)(a)
---

# The Normalized Inducing Action from a Levi Subgroup

For a locally compact Hausdorff group $P$, write $\Delta_P$ for the
modular character in the convention $(R_p)_*\mu=\Delta_P(p)\mu$ for a
left Haar measure $\mu$, where $R_p$ denotes right translation by $p$.
Define $\chi_P\colon P\to\mathbb C^\times$ by
$\chi_P(p)=\sqrt{\Delta_P(p)}$, using the positive square root. For a real
Lie group $H$, write $\mathfrak h$ for its Lie algebra and
$\mathfrak h_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\mathfrak h$.

**Proposition.** Suppose that $P$ is a second-countable finite-dimensional
real Lie group. Then $\chi_P$ is smooth and is trivial on the image
of every continuous homomorphism from a compact group to $P$.

**Proof.** The Haar modular character is continuous, and the positive
square root is continuous and multiplicative. Automatic smoothness of
continuous homomorphisms of finite-dimensional Lie groups gives smoothness.
If $a$ is a value of the character on a compact image, then every power
$a^n$, for $n\in\mathbb Z$, belongs to a bounded subset of the positive
real numbers. This forces $a=1$. $\square$

**Proposition.** Let $q\colon\widetilde P\to P$ be a continuous proper
surjective homomorphism of locally compact Hausdorff groups, with
$\widetilde P$ second countable. Then
$\Delta_{\widetilde P}=\Delta_P\circ q$. In particular this holds for a
double covering homomorphism, and the corresponding half-modular
characters satisfy $\chi_{\widetilde P}=\chi_P\circ q$.

**Proof.** If $\mu$ is a left Haar measure on $\widetilde P$, then
$q_*\mu$ is a left Haar measure on $P$. For $x\in\widetilde P$,
the equality $q\circ R_x=R_{q(x)}\circ q$ gives
$$
(R_{q(x)})_*q_*\mu
=q_*(R_x)_*\mu
=\Delta_{\widetilde P}(x)q_*\mu.
$$
The scalar factor on the left is $\Delta_P(q(x))$. A double covering
homomorphism is proper, so the same formula applies there. Taking
positive square roots proves the assertion about $\chi$. $\square$

**Proposition.** Let $P,L,C,M$ be finite-dimensional real Lie groups,
with $M$ compact. Let $p\colon P\to L$, $j\colon C\to P$,
$i\colon C\to M$, and $k\colon M\to L$ be smooth homomorphisms with
$p\circ j=k\circ i$. Let $(\rho,\sigma)$ be a Harish–Chandra module on
$V$ for the Lie algebra $\mathfrak l_{\mathbb C}$ and the compact group
$M$ acting through $k$. Let $\chi\colon P\to\mathbb C^\times$ be a smooth
character trivial on $j(C)$. There is a complex Lie algebra action
$\delta\colon\mathfrak p_{\mathbb C}\to\operatorname{End}_{\mathbb C}(V)$
given on real tangent vectors by
$$
\delta(Y)=\sigma(dp(Y))+d\chi(Y)\operatorname{id}_V
\qquad (Y\in\mathfrak p).
$$
Here the Lie algebra of $\mathbb C^\times$ is identified with $\mathbb C$
by the tangent map of the inclusion into $\mathbb C$. Writing
$\rho_C=\rho\circ i$, one has
$$
\delta(dj(Z))=d\rho_C(Z),\qquad
\delta(\operatorname{Ad}(j(c))Y)\rho_C(c)
=\rho_C(c)\delta(Y)
$$
for all $Z\in\mathfrak c$, $c\in C$, and $Y\in\mathfrak p$. The
differential $d\rho_C$ is computed in finite-dimensional smooth subspaces
stable under $C$.

**Proof.** The pullback of $\sigma$ along $dp$ preserves Lie brackets.
The complexification of $d\chi$ vanishes on Lie brackets since the
target Lie algebra is abelian, and its scalar action commutes with
every endomorphism of $V$. For $Z\in\mathfrak c$ one has
$d\chi(dj(Z))=0$ and $dp(dj(Z))=dk(di(Z))$. The defining differential
identity for the Levi Harish–Chandra module then yields the first
formula. The second follows from equivariance of $dp$ under the
adjoint actions, invariance of $d\chi$ under conjugation, and covariance
of the Levi Harish–Chandra action. $\square$

**Corollary.** Let $P,K\subset G$ satisfy the Lie subgroup and tangent
spanning hypotheses of the
[[node:unitary_shimura.parabolic_compact_differential|compact realization]].
Assume that $G$ admits a smooth homomorphism into the group of units of
a real Banach algebra with injective differential. Suppose that $P$ is
locally compact and second countable, that
$C=P\cap K$ is compact, and that the homomorphisms to the Levi and its
compact group satisfy the hypotheses of the preceding proposition.
The smooth locally finite part of the space of $\rho_C$-equivariant
functions on $K$ has a $\mathfrak g_{\mathbb C}$-action compatible with
the right translation action of $K$. It restricts to the differentiated
right translation action in compact tangent directions. For
$Y\in\mathfrak p$, its action at the identity is given by
$f\mapsto\delta(Y)f(1)$ with $\chi=\chi_P$.

**Proof.** The character $\chi_P$ is trivial on $C$. The two identities
in the preceding proposition are therefore the compatibility conditions
required by the compact realization theorem. The assertions follow from
that theorem. $\square$

**Proposition.** For the original cocharacter filtration of an affine
real group in a faithful closed matrix realization, suppose that the
filtration and its specialization have the prescribed weight filtration
and block-diagonal formulas. Then the real points of the kernel of
specialization are contractible.

**Proof.** The
[[node:unitary_shimura.cocharacter_conjugation|cocharacter action on the specialization kernel]]
gives maps $\tau_t$ on the real points, with $\tau_1$ the identity and
$\tau_0$ constant at the group identity. In the original matrix
coordinates its $(i,j)$-entry at $(t,u)$ is the $(i,j)$-entry of $u$
multiplied by $t^{\max(m_i-m_j,0)}$, where the $m_i$ are the
cocharacter weights. These functions are jointly continuous. The
real-point matrix inclusion is a topological embedding, so
$(s,u)\mapsto\tau_{1-s}(u)$ is the required homotopy. $\square$

**Corollary.** Under the hypotheses of the preceding proposition,
every continuous homomorphism from the real points of the filtration
group to a Hausdorff abelian topological group is trivial on the real
points of the specialization kernel.

**Proof.** Let $c$ be the defining cocharacter and let $u$ be a real
point of the kernel. For $t\in\mathbb R^\times$, the point $c(t)$ lies
in the filtration group because its matrix is diagonal, and
$\tau_t(u)=c(t)uc(t)^{-1}$. If $\chi$ is such a homomorphism, then
$\chi(\tau_t(u))=\chi(u)$ for all $t\ne0$. By continuity at zero and
the Hausdorff property,
$\chi(u)=\chi(\tau_0(u))=\chi(1)=1$. $\square$

**Proposition.** Let $q\colon\widetilde P\to P$ be a covering
homomorphism of topological groups with kernel of order two. Let
$L\subset P$ be a subgroup with a continuous homomorphic retraction
$p\colon P\to L$. If $\ker p$ is simply connected and locally path
connected, then there is a continuous homomorphic retraction
$\widetilde p\colon\widetilde P\to q^{-1}(L)$ with
$q\circ\widetilde p=p\circ q$, where $q$ on the left is restricted to
$q^{-1}(L)$.

**Proof.** The
[[node:unitary_shimura.simply_connected_subgroup_lift|homomorphic covering section]]
over $\ker p$ is the unique identity-preserving continuous section.
Uniqueness of lifts under conjugation makes its image normal in
$\widetilde P$. The image meets $q^{-1}(L)$ trivially, and every element
of $\widetilde P$ is a product of an element of $q^{-1}(L)$ and an
element in the image of the section. Indeed, for $x\in\widetilde P$,
put $u=p(q(x))^{-1}q(x)\in\ker p$ and let $s(u)$ be its image under the
section. Then $xs(u)^{-1}$ projects to $p(q(x))$. Projection onto
$q^{-1}(L)$ along the normal factor is therefore a homomorphism.
The displayed formula for its value implies continuity. $\square$

**Corollary.** Suppose that the original cocharacter filtration admits an
algebraic Levi projection $p$ with section $s$, so that $p\circ s$ is the
identity and $s\circ p$ is the block-diagonal specialization. Assume
the ambient affine group is locally of finite type over $\mathbb R$.
For a double covering of the real points of the filtration subgroup,
the retraction $s(\mathbb R)\circ p(\mathbb R)$ onto the image of
$s(\mathbb R)$ lifts to a continuous homomorphic retraction onto the
full inverse image of that image.

**Proof.** Injectivity of $s(\mathbb R)$ identifies the kernel of
$s(\mathbb R)\circ p(\mathbb R)$ with the kernel of $p(\mathbb R)$.
The [[lean:Langlands.RealCoveringGroups.cocharacterFiltration_projection_ker_topology|topology of the real projection kernel]]
gives simple connectedness and local path connectedness. Apply the
preceding proposition to the retraction with codomain
$s(\mathbb R)(L(\mathbb R))$, where $L$ is the algebraic Levi. $\square$

**Proposition.** Suppose that $\mathbf P$ is the cocharacter filtration
subgroup of an affine real algebraic group $\mathbf G$ locally of finite
type. Suppose that the block-diagonal specialization is $s\circ p$,
where $p\colon\mathbf P\to\mathbf L$ is an algebraic Levi projection and
$s$ is the inclusion of the closed Levi subgroup into $\mathbf P$.
Write $P,L$ for the images of the real points of these subgroups in
$G=\mathbf G(\mathbb R)$. Then $p$ induces a continuous homomorphic
retraction $r\colon P\to L$. For every double covering homomorphism
$q\colon\widetilde G\to G$ there is a continuous homomorphic retraction
$\widetilde r\colon q^{-1}(P)\to q^{-1}(L)$ whose composite with $q$
equals $r\circ q$.

**Proof.** The real-point inclusions are closed embeddings. Transport
$p(\mathbb R)$ to the image subgroups along the homeomorphisms given by
these embeddings. The homeomorphism for $\mathbf P$ restricts to a
homeomorphism of the projection kernels. The topology of the real
projection kernel and the covering retraction theorem therefore give
the retraction on the two original inverse images. $\square$

**Corollary.** Suppose in addition that $\mathbf G$ is smooth and that
$\theta$ is induced by an algebraic involution of $\mathbf G$ stabilizing
the original split torus $\mathbf T$. Assume that the fixed subgroup
$K=G^\theta$ is compact and that $H$ is in the image of
$\operatorname{Lie}(\mathbf T(\mathbb R))$ in $\mathfrak g$.
For the cocharacter filtration chosen for $H$, take $L$ to be the
real points of the algebraic centralizer of $\exp(H)$ in $\mathbf G$.
Then $P\cap K\subset L$ and
$q^{-1}(P)\cap q^{-1}(K)\subset q^{-1}(L)$. The two retractions in the
preceding proposition restrict to the inclusions on those compact
intersections.

**Proof.** In a faithful diagonal realization of the exponential line,
choose the cocharacter of $\mathbf T$ whose integral weights have the
same strict order as the real weights of that line. Its value at $2$
has algebraic centralizer equal to that of $\exp(H)$. For its filtration
subgroup, the intersection of $P$ and $\theta(P)$ is $L$ by the
opposite-filtration calculation. If $k\in P\cap K$, then
$k=\theta(k)\in\theta(P)$, so $k\in L$. Taking inverse images gives the
second inclusion. Each retraction fixes its Levi subgroup pointwise.
$\square$

For Lie subgroup structures satisfying the tangent and smoothness
hypotheses of the compact realization, the preceding inclusions give
the required compact compatibility of the Levi retractions. In fact,
$P\cap K=L\cap K$ when $L\subset P$ and $P\cap K\subset L$. The map
from the parabolic compact intersection to the Levi compact subgroup
is the inclusion, and its composite with the Levi inclusion is the
restriction of the retraction. The two maps are smooth by automatic
smoothness for continuous homomorphisms. The same argument applies
to the two inverse-image subgroups.

Suppose the imaginary parameter is dominant and the tangent space of
the original Borel radical contains the positive root spaces. The
original real parabolic retraction then has contractible kernel
contained in the Borel. The homeomorphism on projection kernels
transfers contractibility from the algebraic cocharacter
specialization kernel. Its tangent roots have positive pairing
with the imaginary parameter, so dominance places them among the
positive roots of the Borel. The exponential description of the
specialization kernel then gives containment in the Borel radical.

If a complex linear map intertwines two Levi Lie actions, it
intertwines their normalized inducing differentials for a common
projection and a common normalizing character. On real tangent
vectors this follows from the displayed formula for $\delta$, since
the linear map commutes with the scalar term.
