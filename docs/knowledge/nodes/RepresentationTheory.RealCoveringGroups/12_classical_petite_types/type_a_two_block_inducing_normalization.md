---
id: unitary_shimura.type_a_two_block_inducing_normalization
title: Compatibility of the ambient and Levi scalar inducing actions
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_two_block_parabolic_modular
- unitary_shimura.type_a_two_block_root_normalization
- unitary_shimura.type_a_spherical_inducing_character
- unitary_shimura.type_a_parabolic_lie_group
- unitary_shimura.type_a_two_block_levi
- unitary_shimura.normalized_induction_stages
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockInducingNormalization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockStageScalarAction
  declarations:
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation_typeA_twoBlocks
  - Langlands.RealCoveringGroups.typeATwoBlockLeviScalarRepresentation
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation_typeA_eq_stageTwist
verification:
  alignment: pending
---

# Compatibility of the ambient and Levi scalar inducing actions

**Proposition.** Let $P$ be the parabolic for an ordered partition
$J=J_1\sqcup J_2$, with the first block preceding the second.
Let $b$ belong to the ambient upper triangular subgroup, and
write $(b_1,b_2)$ for the two diagonal blocks of its Levi projection.
For real inducing coordinates $\lambda$ on $J$, let $\lambda_1$
and $\lambda_2$ be their restrictions. Let $\sigma_\lambda(b)$ be the
normalized scalar inducing action with trivial compact inducing
character, and use the corresponding definitions in the two blocks.
Then
$$
\sigma_\lambda(b)=
\Delta_P(b)^{1/2}
\sigma_{\lambda_1}(b_1)\sigma_{\lambda_2}(b_2).
$$

**Proof.** The Levi projection leaves every diagonal entry of $b$
unchanged. Thus its coordinatewise logarithm restricts to the
coordinatewise logarithms of the two blocks. The linear parameter
sum decomposes into its two restrictions. The half-sum of the
ambient positive roots differs from the sum of the two block
half-sums by the mixed-block contribution. Evaluation on the
diagonal logarithm and use of the determinant formula for triangular
matrices express that contribution as
$$
\tfrac12\left(|J_2|\log|\det b_1|
              -|J_1|\log|\det b_2|\right).
$$
Its exponential is the half-modular character of $P$ at $b$.
Multiplicativity of the exponential proves the identity. $\square$

**Corollary.** Transport the product of the two scalar actions to
the original Levi Borel $B_L$ by its isomorphism with the two Borel
factors, and denote this action by $\sigma_L$. On
$B_P=r_m^{-1}(B_L)$ take the twist of $\sigma_L\circ r_m$ by the
half-modular character. Its pullback along the original upper
triangular isomorphism $B\simeq B_P$ is the normalized ambient
scalar representation.

**Proof.** The isomorphism $B\simeq B_P$ preserves the original
matrix, and the Levi Borel isomorphism takes the two diagonal
blocks of its projection. Evaluation of the coefficient at an
upper triangular element is therefore exactly the equality in
the proposition. $\square$
