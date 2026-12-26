---
id: unitary_shimura.connected_rank_one_rotation_period
title: The connected smooth rank-one double cover and its two-pi rotation
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.rank_one_rotation_lift
- unitary_shimura.sl2_iwasawa_coordinates
- unitary_shimura.sl2_lie_group
- unitary_shimura.sl2_tangent_matrix
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Discussion following (4.7) and preceding Lemma 4.8, p. 711
  - artifact: abptv-unitary-shimura-2007
    locator: Rank-one integration discussion following (4.3), p. 710
generality:
  reviewed: true
  prompt: Are the original covering group, projection, two-element kernel, connectedness, smooth atlas and two-pi value constructed or proved
    without assuming the required source cover?
  verdict: A connected topological double cover of the original special linear matrix group is constructed by lifting the
    group law to real Iwasawa coordinates and quotienting by the four-pi rotation subgroup. The original given-cover two-pi
    theorem remains proved in its general scope. Pulling back the existing special-linear atlas constructs a compatible smooth
    Lie-group structure and proves that the actual projection is a local diffeomorphism. Integration of root homomorphisms
    and local diffeomorphism for an arbitrary separately supplied target-cover atlas are not asserted here.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedRankOneRotationPeriod
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverConstruction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieGroup
  declarations:
  - Langlands.RealCoveringGroups.doubleCover_not_exists_continuous_section
  - Langlands.RealCoveringGroups.sl2RotationLift_two_pi_eq_z
  - Langlands.RealCoveringGroups.sl2RotationLift_pi_sq
  - Langlands.RealCoveringGroups.Sl2UniversalCover
  - Langlands.RealCoveringGroups.sl2UniversalProjection
  - Langlands.RealCoveringGroups.sl2UniversalProjection_isCoveringMap
  - Langlands.RealCoveringGroups.sl2UniversalProjection_surjective
  - Langlands.RealCoveringGroups.sl2UniversalCoverProjection
  - Langlands.RealCoveringGroups.sl2UniversalCoverProjection_ker_le_center
  - Langlands.RealCoveringGroups.sl2UniversalRotation
  - Langlands.RealCoveringGroups.continuous_sl2UniversalRotation
  - Langlands.RealCoveringGroups.sl2UniversalRotation_zero
  - Langlands.RealCoveringGroups.sl2UniversalRotation_proj
  - Langlands.RealCoveringGroups.sl2UniversalRotation_add
  - Langlands.RealCoveringGroups.sl2UniversalRotation_zpow
  - Langlands.RealCoveringGroups.sl2UniversalCoverProjection_kernel_iff
  - Langlands.RealCoveringGroups.sl2FourPiSubgroup
  - Langlands.RealCoveringGroups.sl2FourPiSubgroup_le_kernel
  - Langlands.RealCoveringGroups.sl2DoubleCoverProjection
  - Langlands.RealCoveringGroups.sl2DoubleCoverKernelElement
  - Langlands.RealCoveringGroups.sl2DoubleCoverKernelElement_sq
  - Langlands.RealCoveringGroups.sl2DoubleCoverKernelElement_ne_one
  - Langlands.RealCoveringGroups.sl2DoubleCoverKernelElement_central
  - Langlands.RealCoveringGroups.sl2DoubleCoverProjection_kernel_iff
  - Langlands.RealCoveringGroups.sl2DoubleCoverProjection_surjective
  - Langlands.RealCoveringGroups.sl2DoubleCover
  - Langlands.RealCoveringGroups.sl2DoubleCover_isCoveringMap
  - Langlands.RealCoveringGroups.sl2DoubleCover_connected
  - Langlands.RealCoveringGroups.sl2CoverChartedSpace
  - Langlands.RealCoveringGroups.sl2Cover_isManifold
  - Langlands.RealCoveringGroups.contMDiff_sl2CoverProjection
  - Langlands.RealCoveringGroups.contMDiffAt_into_sl2Cover_iff
  - Langlands.RealCoveringGroups.contMDiff_into_sl2Cover_iff
  - Langlands.RealCoveringGroups.sl2Cover_isLocalDiffeomorph
  - Langlands.RealCoveringGroups.sl2Cover_lieGroup
  - Langlands.RealCoveringGroups.contMDiff_sl2RotationLift
  - Langlands.RealCoveringGroups.sl2DoubleCoverChartedSpace
  - Langlands.RealCoveringGroups.sl2DoubleCoverIsManifold
  - Langlands.RealCoveringGroups.sl2DoubleCoverLieGroup
  - Langlands.RealCoveringGroups.contMDiff_sl2DoubleCoverProjection
  - Langlands.RealCoveringGroups.sl2DoubleCover_isLocalDiffeomorph
---
# The connected smooth rank-one double cover and its two-pi rotation

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), the rank-one integration discussion following (4.3), p. 710, and the discussion following (4.7) and preceding [Lemma 4.8](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 711. These passages use the connected smooth double cover of the real special linear group and its rotation elements. The explicit covering-space and atlas constructions below supply this source; they are not a separately numbered theorem of ABPTV.

Put $`S=\mathrm{SL}_2(\mathbb R)`$ with its original matrix topology and group law. Let $`R(t)`$ be the clockwise matrix rotation, and let $`A(s)`$ and $`N(x)`$ be the positive diagonal and upper unipotent matrices of [[node:unitary_shimura.sl2_iwasawa_coordinates|the Iwasawa decomposition]]. On the space $`V=\mathbb R^3`$, with coordinates $`(t,s,x)`$, define

$$
P(t,s,x)=R(t)A(s)N(x),\qquad r(t)=(t,0,0).
$$

**Theorem (construction).** The space $`V`$ admits a topological group structure with identity $`(0,0,0)`$ for which $`P:V\to S`$ is a surjective covering homomorphism and

$$
r(t+u)=r(t)r(u),\qquad
\ker P=\lbrace r(2\pi n):n\in\mathbb Z\rbrace\subseteq Z(V).
$$

The space $`V`$ is simply connected. Let $`D=\langle r(4\pi)\rangle`$ be the cyclic subgroup generated by $`r(4\pi)`$. Then $`D`$ is discrete, closed, and central. The quotient group

$$
Q=V/D
$$

with its quotient topology is a connected topological group. The induced homomorphism $`q:Q\to S`$ is a surjective covering map. For $`\epsilon=r(2\pi)D`$,

$$
\epsilon\ne1,\qquad \epsilon^2=1,\qquad
\epsilon\in Z(Q),\qquad \ker q=\lbrace1,\epsilon\rbrace.
$$

Thus $`q`$ is a connected topological central double cover of the original matrix group. Its identity-based lift of $`R`$ takes the value $`\epsilon`$ at $`2\pi`$.

**Proof.** The Iwasawa coordinate homeomorphism identifies $`P`$ with the product of the covering $`t\mapsto e^{it}`$ of the circle and the identity map of $`\mathbb R^2`$. Hence $`P`$ is a surjective covering map. The space $`V`$ is contractible and therefore simply connected.

Lift the continuous map $`(v,w)\mapsto P(v)P(w)`$ from $`V\times V`$ through $`P`$, prescribing the value $`(0,0,0)`$ at the pair of origins. This defines multiplication on $`V`$. Lift $`v\mapsto P(v)^{-1}`$ in the same manner to define inversion. Uniqueness of covering lifts on $`V`$, $`V\times V`$, and $`V\times V\times V`$ proves the two identity laws, the inverse law, and associativity. The lifted maps are continuous by construction, so these operations make $`V`$ a topological group and $`P`$ a homomorphism.

The maps $`(t,u)\mapsto r(t+u)`$ and $`(t,u)\mapsto r(t)r(u)`$ have the same projection and agree at $`(0,0)`$; covering uniqueness proves their equality. The Iwasawa coordinate identities give

$$
P(t,s,x)=1\quad\Longleftrightarrow\quad
e^{it}=1,\space s=0,\space x=0.
$$

The equality $`e^{it}=1`$ is equivalent to $`t\in2\pi\mathbb Z`$, proving the kernel formula. For $`v\in\ker P`$, left and right multiplication by $`v`$ have the same projection and agree at the identity. Connectedness and covering uniqueness imply that these maps coincide. Thus the kernel is central.

The subgroup $`D`$ lies in the discrete fiber $`P^{-1}(1)`$, hence is discrete. A discrete subgroup of a Hausdorff topological group is closed. Centrality implies normality, so the quotient is a topological group. It is connected as the continuous image of $`V`$. The map $`P`$ descends to a surjective homomorphism $`q`$.

The square of $`\epsilon`$ is the class of $`r(4\pi)`$, hence is one. If $`\epsilon=1`$, there would be an integer $`n`$ with $`r(2\pi)=r(4\pi)^n=r(4\pi n)`$. Equality of first coordinates would give $`1=2n`$, a contradiction. Every element of $`\ker q`$ is the class of some $`r(2\pi n)`$ and therefore equals $`\epsilon^n`$. Since $`\epsilon^2=1`$, this class is either $`1`$ or $`\epsilon`$. Both classes lie in the kernel, which proves the asserted equality.

The quotient property of $`P`$ descends through the quotient map $`V\to Q`$, so $`q`$ is a quotient map. Its finite kernel is discrete in the Hausdorff group $`Q`$. The quotient-covering theorem for topological groups therefore shows that $`q`$ is a covering map. The final rotation assertion follows from the general theorem proved below. $`\square`$

Equip $`S`$ with [[node:unitary_shimura.sl2_lie_group|its proved smooth structure]]. Its global coordinate map is

$$
\chi\begin{pmatrix}a&b\\ c&d\end{pmatrix}
=\left(a,c,\frac{ab+cd}{a^2+c^2}\right).
$$

The map $`\chi`$ is an open embedding into $`\mathbb R^3`$.

**Theorem (smooth covering structure).** Let $`U`$ be a topological group and let $`p:U\to S`$ be a group homomorphism whose underlying map is a covering map. There is a smooth atlas on the original space $`U`$ obtained by pulling back the charts of $`S`$ through the local inverse branches of $`p`$. With this atlas, the original group operations on $`U`$ are smooth and $`p`$ is a local diffeomorphism. More precisely, for every real manifold $`N`$, every map $`h:N\to U`$, and every $`x\in N`$,

$$
h\text{ is smooth at }x
\quad\Longleftrightarrow\quad
h\text{ is continuous at }x\text{ and }p\circ h\text{ is smooth at }x.
$$

The corresponding global equivalence also holds. In particular, the constructed homomorphism $`q:Q\to S`$ is a connected smooth central double cover, and its projection is a local diffeomorphism.

**Proof.** The map $`f=\chi\circ p:U\to\mathbb R^3`$ is a local homeomorphism. For each $`u\in U`$, choose an open neighborhood $`W_u`$ of $`u`$ such that $`f|_{W_u}`$ is a homeomorphism onto an open subset of $`\mathbb R^3`$, and use $`f|_{W_u}`$ as a chart. Thus, on the domain of a transition map from the chart at $`u`$ to the chart at $`v`$, the transition is $`f\circ(f|_{W_u})^{-1}`$, which is the identity. All transition maps are smooth, so these charts define a smooth manifold structure with the original topology.

The local criterion for smoothness in charts shows that $`h`$ is smooth at $`x`$ if and only if $`h`$ is continuous at $`x`$ and $`f\circ h`$ is smooth at $`x`$. Since $`\chi`$ is the existing global open chart of $`S`$, smoothness of $`f\circ h`$ is equivalent to smoothness of $`p\circ h`$. This proves the stated criterion and, by applying it at every point, its global version. The same chart calculation proves that $`p`$ is smooth.

The actual multiplication and inversion on $`U`$ are continuous by hypothesis. Their compositions with $`p`$ are, respectively, $`(u,v)\mapsto p(u)p(v)`$ and $`u\mapsto p(u)^{-1}`$. These maps are smooth because $`p`$ is smooth and $`S`$ is a Lie group. The criterion therefore proves smoothness of the original multiplication and inversion on $`U`$.

Let $`s`$ be any local inverse branch of $`p`$. On its open domain, $`s`$ is continuous and $`p\circ s`$ is the identity. The same criterion proves that $`s`$ is smooth. Consequently, $`p`$ is a local diffeomorphism. Applying these conclusions to the constructed topological group $`Q`$ and its covering homomorphism $`q`$ proves the final assertion. $`\square`$


Let $`q:U\to\mathrm{SL}_2(\mathbb R)`$ be an actual topological central double cover with connected total group $`U`$, and let $`z_q\ne1`$ be its distinguished kernel element. Let $`\eta:\mathbb R\to U`$ be the constructed unique continuous lift, based at the identity, of the actual rotation matrix

$$
R(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}.
$$

**Theorem.** One has $`\eta(2\pi)=z_q`$. Consequently, $`\eta(\pi)^2=z_q`$ and $`\eta(\pi)^4=1`$. For the pulled-back smooth atlas, $`\eta`$ is smooth. If $`T:T_1S\to\mathfrak{sl}_2(\mathbb R)`$ is [[node:unitary_shimura.sl2_tangent_matrix|the actual matrix-inclusion differential]] and

$$
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
$$

then

$$
dq_1\bigl(d\eta_0(1)\bigr)=T^{-1}(J).
$$

**Proof.** The preceding lifting theorem gives $`\eta(2\pi)\in\lbrace1,z_q\rbrace`$. Suppose that $`\eta(2\pi)=1`$. The subgroup law then makes $`\eta`$ descend continuously to the circle. Lift the actual diagonal and unipotent curves through $`q`$, based at the identity. Compose these lifts and the descended circle lift with the continuous Iwasawa coordinates of an arbitrary matrix. The factorization theorem gives a continuous section $`s`$ of $`q`$.

Such a section is impossible. The maps $`\mathrm{id}_U`$ and $`s\circ q`$ have the same projection through $`q`$ and agree at $`s(1)`$. Since $`U`$ is connected, uniqueness of covering lifts makes these maps equal. Evaluating at $`1`$ and $`z_q`$ contradicts $`z_q\ne1`$. Thus $`\eta(2\pi)=z_q`$. The subgroup law gives the two remaining identities.

The curve $`\eta`$ is continuous and $`q\circ\eta=R`$, where $`R`$ is smooth. The preceding smoothness criterion proves that $`\eta`$ is smooth. Differentiating $`q\circ\eta=R`$ at zero and using $`\eta(0)=1`$ gives $`dq_1(d\eta_0(1))=dR_0(1)`$. The proved matrix tangent comparison gives $`T(dR_0(1))=J`$, yielding the displayed formula. $`\square`$

The construction establishes the connected smooth source cover and its actual local-diffeomorphism projection. It does not integrate the normalized root Lie homomorphisms. It also does not assert that an arbitrary separately supplied smooth atlas on a target covering group makes that target projection a local diffeomorphism; the smooth atlas here is explicitly constructed from the source projection.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/01_root_rotations/04_coverings_and_periods/connected_rank_one_rotation_period.md) includes supplementary proofs for this entry.
