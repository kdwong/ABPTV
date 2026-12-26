---
id: tori.general_linear_weight_cocharacter
title: The algebraic cocharacter determined by integral weights
kind: theorem
status: staged
primary_topic: AlgebraicGroups.Tori
topics:
- AlgebraicGroups.Tori
uses:
- tori.character_and_cocharacter_lattices
- tori.cocharacter_differential
- affine_group_schemes.real_points_linear_representation
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: The diagonal coroot homomorphism preceding equation (4.7), p. 711; auxiliary algebraic construction from integral weights
verification: {}
lean:
  modules:
    - LanglandsLean.AlgebraicGroups.Tori.GeneralLinearWeightCocharacter
  declarations:
    - Langlands.Tori.generalLinearGammaPoints
    - Langlands.Tori.generalLinearGammaPoints_precomp
    - Langlands.Tori.gammaSpecAlgHom
    - Langlands.Tori.generalLinearGammaPoints_spec
    - Langlands.Tori.generalLinearWeightCocharacter
    - Langlands.Tori.generalLinearWeightCocharacter_real_matrix
    - Langlands.Tori.exists_generalLinear_weight_cocharacter
---

# The algebraic cocharacter determined by integral weights

Let $`n\geq0`$, let $`b=(b_i)_{i\in\lbrace1,\ldots,n\rbrace}`$ be a real
basis of $`\mathbb R^n`$, and let $`m_i\in\mathbb Z`$ for every
basis index $`i`$.

**Construction goal.** There exists an algebraic group homomorphism

$$
\lambda:\mathbb G_{m,\mathbb R}\longrightarrow\mathbf{GL}_{n,\mathbb R}
$$

whose actual real-point action satisfies

$$
\lambda_{\mathbb R}(x)b_i=x^{m_i}b_i
\qquad(x\in\mathbb R^\times).
$$

If $`P`$ is the matrix with columns $`b_i`$, its matrix over every
commutative real algebra is

$$
P\mathrm{diag}(x^{m_i})P^{-1}.
$$

The original real positive exponential curve has derivative

$$
\left.\frac{d}{dt}\right|_{t=0}\lambda_{\mathbb R}(e^t)b_i=m_i b_i.
$$

The source and target are the project's existing multiplicative and
general-linear group schemes. The construction is an element of the
existing algebraic cocharacter group. The action formula is a theorem
about that morphism, rather than a definition of a substitute cocharacter.

The point comparison identifies the general linear group on an
arbitrary test scheme with invertible matrices over its global
sections. Precomposition pulls back the entries. For an affine test
scheme this identification agrees with the algebra-valued matrix
description through the canonical isomorphism of global sections.

**Relation to ABPTV.** This is algebraic background for the diagonal
coroot comparison immediately before (4.7), p. 711. It is not a separately
numbered result of ABPTV.
