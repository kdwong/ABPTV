---
id: unitary_shimura.integrated_root_rotation_periods
title: Periods of root rotations from actual rank-one maps
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.rank_one_rotation_lift
- unitary_shimura.rank_one_cover_endpoint
- unitary_shimura.rank_one_cover_factorization
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.connected_rank_one_rotation_period
- unitary_shimura.metaplectic_roots
- unitary_shimura.sl2_tangent_matrix
- unitary_shimura.lie_group_exponential
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equations (4.6)-(4.7) and the following order discussion, p. 711; paragraph
      preceding Remark 4.10, p. 712
generality:
  reviewed: true
  prompt: Are periods deduced from the constructed actual source rotation, without assuming them or asserting existence of the rank-one maps?
  verdict: The earlier transport theorems assume actual commuting rank-one maps. The constructed-lift theorem instead starts with a given smooth base homomorphism and constructs its smooth lift and rotation through the original smooth double cover. The normalized-curve comparison follows from the full differential identity. All periods follow from the constructed source rotation. The initial algebraic root homomorphism and its algebraic-coroot identity remain unproved.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.IntegratedRootRotationPeriods
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticRootRotationPeriods
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations
  declarations:
  - Langlands.RealCoveringGroups.rootRotation_eq_sl2RotationLift
  - Langlands.RealCoveringGroups.rootRotation_four_pi
  - Langlands.RealCoveringGroups.rootRotation_two_pi_of_factors
  - Langlands.RealCoveringGroups.rootCoverElement_pow_four
  - Langlands.RealCoveringGroups.rootCoverElement_sq_of_factors
  - Langlands.RealCoveringGroups.rootRotation_half_integral_eigenvalue
  - Langlands.RealCoveringGroups.rootRotation_integral_eigenvalue_of_factors
  - Langlands.RealCoveringGroups.rootRotation_pi_sq_eq_kernelImage
  - Langlands.RealCoveringGroups.rootCoverElement_sq_eq_kernelImage
  - Langlands.RealCoveringGroups.rootCoverElement_sq_eq_z_iff_metaplectic
  - Langlands.RealCoveringGroups.rootCoverElement_sq_eq_one_iff_not_metaplectic
  - Langlands.RealCoveringGroups.rootRotation_two_pi_of_not_metaplectic
  - Langlands.RealCoveringGroups.mfderiv_map_sl2Rotation
  - Langlands.RealCoveringGroups.map_sl2Rotation_eq_lieGroupExp
  - Langlands.RealCoveringGroups.map_neg_one_eq_lieGroupExp
  - Langlands.RealCoveringGroups.lieGroupExp_two_pi_sl2_generator
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.mfderiv_eq_map_sl2Rotation
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.project_eq_map_sl2Rotation
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.project_pi_eq_map_neg_one
  - Langlands.RealCoveringGroups.rootRotation_eq_sl2RotationLift_of_differential
  - Langlands.RealCoveringGroups.normalizedRootRotation_pi_mem_preimage_iff
  - Langlands.RealCoveringGroups.exists_smooth_rankOneLift_with_rotation
  - Langlands.RealCoveringGroups.doubleCover_orderOf_eq_four_of_sq_eq_z
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.four_pi_of_integrates
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.half_integral_eigenvalue_of_integrates
---

# Periods of root rotations from actual rank-one maps

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Equations (4.6)-(4.7) and the following order discussion, p. 711; paragraph preceding [Remark 4.10](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 712. This entry proves the period, square, and spectral consequences for the specified actual rank-one maps and matching differentials. Existence of those maps is a separate part of the full root-rotation theorem.

Let $p:E\to G$ and $q:U\to\operatorname{SL}_2(\mathbb R)$ be actual topological central double covers, with distinguished kernel elements $\epsilon$ and $z_q$. The total group $U$ is a topological group. Let $F:U\to E$ be a continuous group homomorphism and $f:\operatorname{SL}_2(\mathbb R)\to G$ a group homomorphism satisfying $p\circ F=f\circ q$. Let $K,M\subseteq G$ be subgroups. Let $\gamma:\mathbb R\to p^{-1}(K)$ be a continuous one-parameter subgroup based at the identity.

Suppose that $G$ is a Hausdorff real Lie group without boundary, that the actual curves $t\mapsto p(\gamma(t))$ and $t\mapsto f(R(t))$ are smooth, and that their actual derivatives at zero agree. Here $R(t)$ is the literal matrix rotation, and $\eta$ is its constructed identity-based lift through $q$.

**Theorem.** For every $t\in\mathbb R$, one has $\gamma(t)=F(\eta(t))$ in $E$. Consequently,
$$
\gamma(4\pi)=1.
$$
If $F$ factors through $q$ as a group homomorphism, then $\gamma(2\pi)=1$.

**Corollary.** Suppose $\gamma(\pi)\in p^{-1}(M)$, so that the prescribed element $\widetilde m=\gamma(\pi)$ is defined there. Then $\widetilde m^4=1$. If $F$ factors through $q$, then $\widetilde m^2=1$.

**Corollary.** For every smooth finite-dimensional complex representation of $p^{-1}(K)$, provided $\gamma$ is smooth for its given Lie structure, the imaginary differential at the actual generator of $\gamma$ has half-integral eigenvalues. Its eigenvalues are integral in the factoring case.

**Theorem.** Suppose additionally that $U$ is connected. Then
$$
\gamma(\pi)^2=F(z_q)
$$
in the original covering group $E$. If the actual groups have compatible specified smooth structures, $q$ is a local diffeomorphism, and $F$ is smooth, one has
$$
\widetilde m^2=\epsilon\quad\Longleftrightarrow\quad F\text{ is metaplectic},
\qquad
\widetilde m^2=1\quad\Longleftrightarrow\quad F\text{ is not metaplectic},
$$
whenever the explicit membership needed to form $\widetilde m$ holds. Here metaplecticity is the existing absence of smooth factorization through the actual linear special linear group. In the nonmetaplectic case the actual rotation has period $2\pi$.

**Proof.** The projected curves are one-parameter subgroups with equal actual tangent generators, hence are equal. Covering-lift uniqueness gives $\gamma=F\circ\eta$. The constructed source rotation has period $4\pi$. In the factoring case write $F=\Psi\circ q$ and use $q(\eta(2\pi))=R(2\pi)=1$. The subgroup law gives the corresponding powers of the endpoint, and the actual periodic-spectrum theorem gives the spectral conclusions. For connected $U$, the connected rank-one period theorem gives $\eta(\pi)^2=z_q$. Applying $F$ gives the asserted square. The proved smooth-factorization and kernel-image criteria identify its two alternatives with metaplecticity and nonmetaplecticity. $\square$

The rank-one maps and their actual differential comparison are explicit hypotheses. No period or global base-curve identity is assumed. The nontrivial square in the connected nonfactoring case uses the connected rank-one period theorem, not merely a four-pi period. The source cover and its compatible smooth structure are now constructed in [[node:unitary_shimura.connected_rank_one_rotation_period]]. Algebraic integration of the root Lie homomorphisms and the algebraic-coroot comparison giving endpoint membership remain separate obligations.

**Theorem (comparison from the differential of a rank-one homomorphism).** Let $S=\mathrm{SL}_2(\mathbb R)$ with its original matrix group and the specified smooth structure. Let $T:T_1S\to\mathfrak{sl}_2(\mathbb R)$ be the proved tangent Lie algebra isomorphism. Put $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ and $R(t)=\left(\begin{smallmatrix}\cos t&\sin t\\-\sin t&\cos t\end{smallmatrix}\right)$. Let $G$ be a Hausdorff real Lie group without boundary and with complete normed model space. For every smooth homomorphism $f:S\to G$, put $Z=df_1(T^{-1}J)$. Then
$$
(f\circ R)'(0)=Z,\qquad
f(R(t))=\exp_G(tZ)\quad(t\in\mathbb R),
$$
and consequently
$$
f(-I)=\exp_G(\pi Z),\qquad \exp_G(2\pi Z)=1.
$$

Let $D$ be a group with a specified real manifold structure, let $i:D\to G$ be a smooth homomorphism, and let $\gamma:\mathbb R\to D$ be a normalized smooth one-parameter subgroup for $\varphi:\mathfrak{sl}_2(\mathbb R)\to\operatorname{Lie}(G)$. Suppose that the full differential identity $df_1=\varphi\circ T$ holds. Then
$$
i(\gamma(t))=f(R(t))\quad(t\in\mathbb R),\qquad i(\gamma(\pi))=f(-I).
$$
Thus the equality of projected derivatives required by the preceding period theorem follows from the differential identity. In the covering application $D=p^{-1}(K)$ and $i$ is the restriction of $p$. For every subgroup $M\subseteq G$,
$$
\gamma(\pi)\in p^{-1}(M)\quad\Longleftrightarrow\quad f(-I)\in M.
$$
No endpoint membership is assumed in this equivalence.

**Proof.** The chain rule and $T(R'(0))=J$ give the first derivative identity. The curve $f\circ R$ is a smooth one-parameter subgroup, so its exponential characterization gives the formula for every $t$. Evaluation at $\pi$ and $2\pi$ gives the two displayed consequences. Under $df_1=\varphi\circ T$, the curves $i\circ\gamma$ and $f\circ R$ have the same tangent generator $\varphi(J)$. Uniqueness of one-parameter subgroups identifies the entire curves. Evaluation at $\pi$ proves the endpoint identity; the definition of an inverse-image subgroup then gives the membership equivalence. $\square$

The homomorphism $f$ remains given in this comparison theorem. Its existence and the identity $f(-I)=\alpha^\vee(-1)$ for an algebraic root homomorphism remain obligations of the full theorem.

## Construction of the lifted rotation

**Theorem.** Let $p:E\to G$ be a smooth central double cover of finite-dimensional Hausdorff real Lie groups without boundary. Let $f:\mathrm{SL}_2(\mathbb R)\to G$ be a smooth group homomorphism. Let $q:U\to\mathrm{SL}_2(\mathbb R)$ be the constructed connected smooth double cover, with distinguished kernel element $z_q$, and let $\eta:\mathbb R\to U$ be its constructed identity-based rotation lift. There exists a unique smooth group homomorphism $F:U\to E$ satisfying $p\circ F=f\circ q$. Put $\gamma(t)=F(\eta(t))$ for every $t\in\mathbb R$. Then $\gamma$ is a smooth one-parameter subgroup and
$$
p(\gamma(t))=f(R(t)),\qquad
\gamma(4\pi)=1,\qquad
\gamma(2\pi)=\gamma(\pi)^2=F(z_q).
$$
Moreover,
$$
F\text{ is metaplectic}\ \Longleftrightarrow\ \gamma(\pi)^2=\epsilon,
\qquad
F\text{ is not metaplectic}\ \Longleftrightarrow\ \gamma(2\pi)=1.
$$
In the metaplectic case, $\gamma(\pi)$ has exact order four.

**Proof.** The theorem on smooth inverses of finite-kernel covering homomorphisms shows that $p$ is a local diffeomorphism for its prescribed Lie-group structures. Apply the constructed rank-one lifting theorem to obtain $F$, and compose with $\eta$. The subgroup law, smoothness and projection identity follow by composition. The source identities $\eta(4\pi)=1$ and $\eta(2\pi)=\eta(\pi)^2=z_q$ give the displayed formulas. Smooth descent through the constructed local diffeomorphism $q$ identifies nonfactorization with $F(z_q)\ne1$. The commuting diagram places $F(z_q)$ in $\{1,\epsilon\}$, proving the alternatives. If $\gamma(\pi)^2=\epsilon$, then $\gamma(\pi)^4=1$ and $\gamma(\pi)^2\ne1$; its order is therefore four. $\square$

**Corollary.** Under the differential comparison hypotheses of the preceding theorem for a normalized compact rotation, the four-pi period follows from the given base homomorphism alone. Consequently every eigenvalue of the actual imaginary representation differential is half-integral. No source cover, lifted homomorphism, or period is an additional hypothesis of this corollary: the source cover and lifted homomorphism are supplied by the proved constructions.

**Proof.** Construct the lift $F$ and identify the normalized compact rotation with $F\circ\eta$ by the preceding differential comparison. The four-pi period follows from the source rotation. Apply the periodic-spectrum theorem to the actual smooth compact representation. $\square$

The initial base homomorphism $f$ and, for the corollary, its differential identity remain hypotheses. Their construction from the algebraic root and the algebraic-coroot identity are still required for the full root-rotation theorem.
