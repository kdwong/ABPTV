---
id: unitary_shimura.rank_one_lie_integration
title: Integration of rank-one Lie homomorphisms and descent to SL2
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.connected_rank_one_rotation_period
- unitary_shimura.sl2_tangent_matrix
- unitary_shimura.rank_one_cover_factorization
- unitary_shimura.semisimple_root_normalization
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Integration paragraph following equation (4.3), p. 710
generality:
  reviewed: true
  prompt: Are universal integration, its actual differential, uniqueness and the descent criterion proved without assuming an integrating group map?
  verdict: Lie II constructs the unique smooth map on the existing universal cover for every specified Lie homomorphism. The derived-Cartan application constructs the normalized Lie homomorphism as well. Descent to the original real SL2 is equivalent to the explicit two-pi condition; its vanishing for the original algebraic group and the algebraic coroot comparison are not claimed.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.UniversalRankOneIntegration
  declarations:
  - Langlands.RealCoveringGroups.sl2UniversalCoverChartedSpace
  - Langlands.RealCoveringGroups.sl2UniversalCoverIsManifold
  - Langlands.RealCoveringGroups.sl2UniversalCoverLieGroup
  - Langlands.RealCoveringGroups.contMDiff_sl2UniversalCoverProjection
  - Langlands.RealCoveringGroups.sl2UniversalCoverProjection_isLocalDiffeomorph
  - Langlands.RealCoveringGroups.sl2UniversalTangentLieEquiv
  - Langlands.RealCoveringGroups.sl2UniversalTangentLieEquiv_apply
  - Langlands.RealCoveringGroups.universalRankOneHom
  - Langlands.RealCoveringGroups.contMDiff_universalRankOneHom
  - Langlands.RealCoveringGroups.universalRankOneHom_mfderiv
  - Langlands.RealCoveringGroups.universalRankOneHom_unique
  - Langlands.RealCoveringGroups.universalRankOneHom_factors_iff
  - Langlands.RealCoveringGroups.universalRankOneHom_descent_mfderiv
---

# Integration of rank-one Lie homomorphisms and descent to SL2

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), the integration paragraph following (4.3), p. 710. This entry supplies a general Lie-theoretic integration step used in that paragraph. ABPTV does not state it as a separately numbered theorem.

The standard integration theorem is reused from [Ramiro Lafuente's Lie II formalization](https://github.com/ramlaf/lean-LieGroups/blob/a8a082a47a0be44919942743a941c6b46bd07649/LieGroups/LieII.lean). Its required supporting proofs have been checked with this project's Lean 4.33 and existing pinned Mathlib. Neither a new integration axiom nor an integrating group map is assumed.

Let $`S=\mathrm{SL}_2(\mathbb R)`$ be the original matrix group, let $`q:U\to S`$ be the already constructed simply connected universal covering group, and equip $`U`$ with the smooth structure pulled back through $`q`$. Let $`T:\mathrm{Lie}(S)\to\mathfrak{sl}_2(\mathbb R)`$ be the existing tangent Lie algebra isomorphism. Put $`e=T\circ dq_1`$. Let $`G`$ be a finite-dimensional Hausdorff real Lie group, with a boundaryless model.

**Theorem.** The actual differential $`e`$ is a Lie algebra isomorphism. For every Lie algebra homomorphism $`\varphi:\mathfrak{sl}_2(\mathbb R)\to\mathrm{Lie}(G)`$, there exists a unique smooth group homomorphism $`F:U\to G`$ satisfying

$$
dF_1=\varphi\circ e.
$$

Put

$$
R(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix},
$$

and write $`r(t)`$ for its already constructed lift to $`U`$ based at the identity.

**Theorem.** For the constructed homomorphism $`F`$, the following assertions are equivalent:

1. $`F(r(2\pi))=1`$.
2. There exists a smooth group homomorphism $`\Phi:S\to G`$ satisfying $`\Phi\circ q=F`$.

Every such $`\Phi`$ satisfies $`d\Phi_1=\varphi\circ T`$.

**Proof.** The projection $`q`$ is a smooth local diffeomorphism, so its actual differential is bijective. Naturality of the tangent Lie bracket under a smooth group homomorphism shows that $`dq_1`$ preserves the bracket. Thus $`e`$ is a Lie algebra isomorphism. Apply Lie's second theorem to the simply connected group $`U`$ and the homomorphism $`\varphi\circ e`$.

The kernel of $`q`$ consists exactly of the elements $`r(2\pi n)`$ for $`n\in\mathbb Z`$, and these are the integral powers of $`r(2\pi)`$. Therefore the first assertion is equivalent to $`\ker(q)\subseteq\ker(F)`$, which gives the unique group homomorphism $`\Phi`$ through the surjective projection $`q`$. Its smoothness follows from the local smooth inverses of $`q`$. Conversely, any such factorization sends $`r(2\pi)`$ to the identity. Finally, differentiating $`\Phi\circ q=F`$ gives $`d\Phi_1\circ dq_1=\varphi\circ T\circ dq_1`$. Surjectivity of $`dq_1`$ gives the asserted differential identity. $`\square`$

This universal-cover theorem expresses descent by $`F(r(2\pi))=1`$. The separate affine integration theorem now proves that condition on the original algebraic real-point group. Neither that period nor the algebraic coroot identity is an assumption of the integration theorem above. This entry is not a witness for the full root-rotation theorem.

**Corollary (derived-Cartan roots).** Suppose that the actual tangent Lie
algebra $`\mathfrak g=\mathrm{Lie}(G)`$ has central solvable radical. Let
$`\mathfrak d=[\mathfrak g,\mathfrak g]`$, and let $`\mathfrak b`$ be a
splitting Cartan subalgebra of $`\mathfrak d`$. Let $`\theta`$ be a smooth
group automorphism with smooth inverse, and assume that its differential
restricts to a Cartan involution on $`\mathfrak d`$ and acts as minus the
identity on $`\mathfrak b`$. These are the explicit hypotheses of
[[node:unitary_shimura.semisimple_root_normalization|the derived-Cartan normalization theorem]]. For every root $`\alpha`$ of $`\mathfrak b`$ in
$`\mathfrak d`$, there exist a nonzero normalized Lie homomorphism
$`\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$ and a smooth
homomorphism $`F_\alpha:U\to G`$ such that

$$
\varphi_\alpha(H)=H_\alpha,\qquad
\varphi_\alpha(E)\in\mathfrak g_\alpha,\qquad
\varphi_\alpha(-X^{\mathsf T})=d\theta_1(\varphi_\alpha(X)),
\qquad
d(F_\alpha)_1=\varphi_\alpha\circ e.
$$

Here

$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},
$$

$`H_\alpha`$ is the existing Killing-form coroot in $`\mathfrak d`$, and
$`\mathfrak g_\alpha`$ denotes the corresponding weight space in the
original ambient Lie algebra. The homomorphism $`F_\alpha`$ is unique for
the constructed $`\varphi_\alpha`$.

**Proof.** Construct $`\varphi_\alpha`$ by the cited normalization theorem,
then apply the universal integration theorem. Neither homomorphism is
an assumption. $`\square`$

The corollary retains the hypotheses displayed above. Identifying this
derived Cartan and its roots with those of the original algebraic torus
is not inferred from these hypotheses alone.

The earlier Lean edition contains supporting arguments in [`ReductiveRootIntegration.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ReductiveRootIntegration.lean#L69).
