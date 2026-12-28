---
id: unitary_shimura.algebraic_coroot_differential
title: The differential of the original algebraic coroot
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.algebraic_cartan_lie_comparison
- tori.cocharacter_differential
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Normalization following equation (4.3), p. 710; diagonal coroot identity preceding (4.7), p. 711
  - artifact: milne-algebraic-groups-2022
    locator: Theorem 21.11(d)-(e) and Section 21.24, pp. 428-432
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCorootComparison
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootReflection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanCoroot
  declarations:
  - Langlands.RealCoveringGroups.exists_algebraic_coroot_with_differential
  - Langlands.RealCoveringGroups.characterKernelIdentityComponent
  - Langlands.RealCoveringGroups.characterKernelIdentityComponentι
  - Langlands.RealCoveringGroups.IsAlgebraicRootReflection
  - Langlands.RealCoveringGroups.IsAlgebraicCoroot
  - Langlands.RealCoveringGroups.existsUnique_algebraicCoroot_and_mfderiv_eq
  - Langlands.RealCoveringGroups.existsUnique_algebraicCoroot_and_mfderiv_eq_with_nonzero_weight
  - Langlands.RealCoveringGroups.existsUnique_algebraicCoroot_and_mfderiv_eq_of_geometricMaximality
generality:
  reviewed: true
  prompt: Is the comparison about the original algebraic coroot rather than an unspecified cocharacter with a prescribed differential?
  verdict: Starting with an algebraic root of the original torus, the proof identifies the algebraic reflection by the centralizer of the identity component of the root kernel. The unique algebraic coroot for this reflection has the canonical derived Lie coroot as its differential.
---

# The differential of the original algebraic coroot

This is Comparison A1.2 in the Section 4 proof.

Let $`\mathbf G`$ be a connected split reductive real algebraic group, let $`G=\mathbf G(\mathbb R)`$ have its usual compatible Lie structure, and let $`\mathbf A`$ be a split maximal torus. Let $`\theta`$ be a Cartan involution and $`\mathbf B`$ a real Borel subgroup satisfying $`\mathbf A(\mathbb R)=\mathbf B(\mathbb R)\cap\theta(\mathbf B(\mathbb R))`$. Use the identifications of
[[node:unitary_shimura.algebraic_cartan_lie_comparison|Comparison A1.1]].
Put $`\mathfrak g=\mathrm{Lie}(G)`$, $`D=[\mathfrak g,\mathfrak g]`$, and $`\mathfrak a=\mathrm{Lie}(\mathbf A(\mathbb R))\subseteq\mathfrak g`$.

For an algebraic root $`\alpha`$, let

$$
\alpha^\vee:\mathbb G_{m,\mathbb R}\longrightarrow\mathbf A
$$

be its original algebraic coroot, and let $`\iota:\mathbf A\hookrightarrow\mathbf G`$ be the original inclusion. Write $`\dot\alpha=d(\alpha_{\mathbb R})_1`$. Put $`\mathfrak b=\mathfrak a\cap D`$ and $`\beta=\dot\alpha|_{\mathfrak b}`$. The restriction of the intrinsic Killing form $`B_D`$ to $`\mathfrak b`$ is positive definite by A1.1. Let $`T_\beta\in\mathfrak b`$ be the unique vector satisfying $`B_D(T_\beta,x)=\beta(x)`$ for every $`x\in\mathfrak b`$. The canonical Lie coroot is

$$
H_\alpha^{\mathrm{Lie}}=\frac{2}{\beta(T_\beta)}T_\beta.
$$

The denominator is nonzero: the root vanishes on the center, $`\mathfrak a=\mathfrak z(\mathfrak g)\oplus\mathfrak b`$, and $`\dot\alpha\ne0`$, so $`\beta\ne0`$; hence $`\beta(T_\beta)=B_D(T_\beta,T_\beta)>0`$.

**Theorem.** With the usual identification $`T_1\mathbb R^\times=\mathbb R`$,

$$
d\bigl((\iota\circ\alpha^\vee)_{\mathbb R}\bigr)_1(1)
=H_\alpha^{\mathrm{Lie}}.
$$

**Role in the proof.** The proved ambient normalization theorem gives $`\varphi_\alpha(H)=H_\alpha^{\mathrm{Lie}}`$, where $`H=\mathrm{diag}(1,-1)`$. The present equality supplies the hypothesis of
[[node:unitary_shimura.rank_one_coroot_comparison|the all-parameter diagonal-comparison theorem]].
It thereby identifies the smooth integration on every nonzero real diagonal parameter, including $`-1`$.

Let $`K=\ker\alpha`$ be the scheme-theoretic kernel of the root character and let $`K^\circ`$ be its identity component. The algebraic reflection in $`\alpha`$ acts on $`\mathbf A`$ by conjugation by a real point of its normalizer in $`Z_{\mathbf G}(K^\circ)`$ and acts nontrivially on $`\mathbf A`$. The coroot is the cocharacter $`c`$ satisfying $`\alpha\circ c(u)=u^2`$ and $`s(t)=t\thinspace c(\alpha(t))^{-1}`$ for this action $`s`$. Here $`Z_{\mathbf G}(K^\circ)`$ denotes the group of elements whose conjugation restricts to the identity on the subgroup scheme $`K^\circ`$. The characterization of the reflection and the coroot through the rank-one centralizer is the one used in the algebraic construction of the root datum. [Conrad and Feng, *Reductive Groups over Fields*, Proposition G.1.9](https://math.stanford.edu/~conrad/249BW16Page/handouts/AMSalggroups2.pdf#page=227)

## Proof

**Proof.** Write $`H_\alpha=d((\iota\circ\alpha^\vee)_{\mathbb R})_1(1)`$. Since the coroot factors through $`\mathbf A`$, one has $`H_\alpha\in\mathfrak a`$. Choose a real representative $`n_\alpha\in N_{\mathbf G}(\mathbf A)(\mathbb R)`$ of the algebraic root reflection $`s_\alpha`$. The representative and the following root datum identities are given by the split rank-one theorem. [Milne, *Algebraic Groups*, Theorem 21.11(d)–(e)](https://www.jmilne.org/math/Books/iAG2022.pdf)

$$
s_\alpha(\chi)=\chi-\langle\chi,\alpha^\vee\rangle\alpha,
\qquad \langle\alpha,\alpha^\vee\rangle=2.
$$

The first identity gives the equality of morphisms of $`\mathbf A`$ expressed by

$$
n_\alpha t n_\alpha^{-1}=t\thinspace\alpha^\vee(\alpha(t)^{-1}).
$$

Indeed, evaluation by every algebraic character gives the same value on both sides, and the coordinate characters of a split torus separate its morphisms. The second identity gives $`\alpha\circ\alpha^\vee(u)=u^2`$. Differentiating these two identities at the identity gives

$$
\mathrm{Ad}(n_\alpha)x=x-\dot\alpha(x)H_\alpha\quad(x\in\mathfrak a),
\qquad \dot\alpha(H_\alpha)=2.
$$

Choose $`x\in\mathfrak b`$ with $`\beta(x)\ne0`$. The automorphism $`\mathrm{Ad}(n_\alpha)`$ preserves the derived ideal $`D`$. Therefore $`\beta(x)H_\alpha=x-\mathrm{Ad}(n_\alpha)x\in D`$, and hence $`H_\alpha\in\mathfrak b`$.

The restriction of $`\mathrm{Ad}(n_\alpha)`$ to $`D`$ preserves $`B_D`$. It sends $`H_\alpha`$ to $`-H_\alpha`$ and fixes every $`x\in\ker\beta\subseteq\mathfrak b`$. Thus

$$
B_D(H_\alpha,x)=B_D(-H_\alpha,x)=-B_D(H_\alpha,x),
$$

which gives $`B_D(H_\alpha,x)=0`$ for every such $`x`$. The $`B_D`$-orthogonal complement of $`\ker\beta`$ in $`\mathfrak b`$ is the line $`\mathbb R T_\beta`$. Consequently $`H_\alpha=cT_\beta`$ for a real number $`c`$. Applying $`\beta`$ yields $`2=c\beta(T_\beta)`$, and therefore

$$
H_\alpha=\frac{2}{\beta(T_\beta)}T_\beta=H_\alpha^{\mathrm{Lie}}.
$$

This completes the proof. $`\square`$

**Formal proof.** The declaration `exists_algebraic_coroot_with_differential` constructs a real normalizer representative whose conjugation acts nontrivially on the original torus and fixes the scheme-theoretic root kernel. It supplies a unique cocharacter with pairing $`2`$ and the reflection formula for this action, and computes its differential.

To identify the action, let $`n`$ be any real normalizer representative centralizing $`K^\circ`$ whose action on the torus is nontrivial. For $`x\in\ker\dot\alpha`$, the one-parameter subgroup $`t\mapsto\exp(tx)`$ lies in $`K(\mathbb R)`$ by naturality of the exponential. Its image in the underlying topological space of $`K`$ is connected and contains the identity. Each point therefore factors through the open subscheme $`K^\circ`$. Conjugation by $`n`$ fixes this one-parameter subgroup, so its differential fixes $`\ker\dot\alpha`$. Preservation of the derived Killing form gives either the identity or the canonical Lie reflection on the ambient Cartan. The identity is excluded because homomorphisms of split tori are determined by their differentials. Hence every such representative induces the same torus automorphism, which is the algebraic root reflection.

The declaration `existsUnique_algebraicCoroot_and_mfderiv_eq` proves this uniqueness, identifies the cocharacter constructed above with the algebraic coroot, and proves the displayed differential equality. The declaration `existsUnique_algebraicCoroot_and_mfderiv_eq_of_geometricMaximality` starts with an algebraic root of the original adjoint action and supplies the Lie root and Cartan identifications by A1.1.

The earlier [character formula](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CorootReflectionRealPoints.lean#L634) derives the identity of torus morphisms from the action of a supplied reflection representative on characters and the character–coroot pairing. The earlier [differential formula](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CorootReflectionRealPoints.lean#L520) differentiates those identities in the regular-function atlas to obtain the same equality.

The declaration `exists_ambient_cartan_root_reflection_of_algebraicGroup` constructs, under the ambient Cartan and Cartan-involution hypotheses, the real point obtained from the rotation by $`\pi/2`$ under the normalized rank-one homomorphism. Its adjoint action on the ambient Cartan is $`x\mapsto x-\dot\alpha(x)H_\alpha^{\mathrm{Lie}}`$. It negates the diagonal generator by the matrix conjugation formula in $`\mathrm{SL}_2(\mathbb R)`$. For $`x\in\ker\dot\alpha`$, the root equation and the Cartan involution show that $`x`$ commutes with the compact generator. Under a faithful smooth linear representation, the corresponding one-parameter subgroups are exponentials of commuting endomorphisms. Differentiating their commutation shows that the quarter rotation fixes $`x`$.

The declaration `exists_torus_conjugationIso_of_ambient_reflection` transfers a normalized reflection on the ambient Cartan to an involution of the original closed split torus as a group scheme, under the tangent identification of A1.1. It also computes the differential of the torus involution. The proof uses the squares of real points to detect factorization through the closed immersion and to prove that homomorphisms out of the split torus are determined by their tangent maps.

The declaration `lieEquiv_restrict_eq_id_or_reflection_of_fixes_root_ker` proves that a Lie automorphism preserving the ambient Cartan and fixing the root kernel pointwise acts on the Cartan by the identity or by the canonical reflection. Its restriction to the derived ideal preserves the intrinsic Killing form, and hence acts by $`1`$ or $`-1`$ on the coroot line orthogonal to the derived root kernel.

The declaration `exists_generalLinear_cocharacter_of_rankOne` constructs an algebraic cocharacter of the original general linear group whose value at a positive real unit $`e^t`$ is the matrix exponential of $`t`$ times the diagonal generator in the given real rank-one representation. It uses an eigenbasis with integral weights and the algebraic cocharacter defined by those weights.

The declaration `exists_cocharacter_of_ambient_rankOne` chooses a faithful closed matrix realization of the original ambient algebraic group. If the diagonal generator of the rank-one Lie homomorphism is the image of a tangent vector of the original closed subgroup, the matrix cocharacter factors through that subgroup. For the original torus this gives an algebraic cocharacter with differential $`H_\alpha^{\mathrm{Lie}}`$ by testing factorization on the squares of real units.

The declaration `IsSplitTorus.isCommMonObj` proves that the original split torus is commutative as a group scheme. For an algebraic endomorphism $`q`$ of this torus, `IsSplitTorus.exists_id_mul_inv_hom` constructs the algebraic endomorphism $`t\mapsto t q(t)^{-1}`$. The declaration `exists_multiplicativeGroup_hom_eq_zpow` proves that every endomorphism of the original real multiplicative group scheme is an integer power morphism. In particular, the composite of a character and a cocharacter is a power morphism on the original multiplicative group.

The declaration `character_cocharacter_pair_eq_zpow_of_differential` identifies the exponent of the composite with the derivative of the character evaluated on the infinitesimal generator of the cocharacter. The earlier [uniqueness argument](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CorootReflectionRealPoints.lean#L597) proves that at most one cocharacter has pairing $`2`$ with the root and satisfies the normalized algebraic conjugation formula. This uniqueness allows different real representatives in the two conjugation identities.

The declaration `exists_character_action_of_normalized_torus_reflection` derives the action on the character lattice from the algebraic torus formula. If $`s(t)=t\thinspace c(\alpha(t))^{-1}`$ and $`\alpha\circ c`$ is the square morphism, then $`s^*\chi=\chi\alpha^{-m_\chi}`$ for every algebraic character $`\chi`$, where $`\chi\circ c`$ is the power morphism with exponent $`m_\chi`$ and $`m_\alpha=2`$.

The declaration `splitTorus_reflection_hom_eq_of_tangent_sub` compares algebraic endomorphisms of the original split torus. If $`ds_1=1-dq_1`$, then $`s(t)=t\thinspace q(t)^{-1}`$ as morphisms of group schemes. Indeed, $`t\mapsto t\thinspace q(t)^{-1}`$ is an algebraic endomorphism, and differentiation at the identity gives $`1-dq_1`$. The equality of morphisms follows from determination of split-torus homomorphisms by their tangent maps.

The declaration `algebraic_coroot_identities_of_tangent_reflection` applies this comparison to $`q=c\circ\alpha`$. If $`c`$ has the prescribed diagonal differential and $`n`$ induces the normalized reflection on the ambient Cartan, the declaration proves that $`\alpha\circ c`$ is the square morphism and that conjugation by $`n`$ induces the nonidentity torus involution $`t\mapsto t\thinspace c(\alpha(t))^{-1}`$. These identities hold as morphisms of the original group schemes.

The declaration `characterRealValue_mvfderiv_eq_mfderiv` identifies the scalar-valued character differential used in A1.1 with the unit-valued character differential used here. The inclusion $`\mathbb R^\times\hookrightarrow\mathbb R`$ has identity differential in the usual real-unit chart.

The declaration `reflection_fixes_character_kernel` proves that a torus automorphism satisfying the algebraic reflection formula fixes the kernel of the character on points over every test scheme. The declaration `conjugationByRealPoint_fixes_character_kernel` proves the corresponding centralization assertion in the original ambient group. In particular, the representative centralizes $`(\ker\alpha)^\circ`$. Its nonidentity action on $`\mathbf A`$ therefore represents $`s_\alpha`$, the unique nonidentity element of the Weyl group of $`C_{\mathbf G}((\ker\alpha)^\circ)`$ relative to $`\mathbf A`$. The algebraic formula for this action characterizes the original coroot. [Milne, *Algebraic Groups*, Theorem 21.11(d)–(e)](https://www.jmilne.org/math/Books/iAG2022.pdf)

The declaration `cocharacter_eq_of_fixed_reflection_formula` proves this last uniqueness assertion on the original group schemes. Equality of the reflection formulas for two cocharacters gives equality of their composites with $`\alpha`$. Precomposition with the normalized cocharacter gives equality after the square morphism of $`\mathbb G_{m,\mathbb R}`$, and square real points distinguish the two cocharacters.

The earlier [kernel argument](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LieGroupExponential.lean#L216) proves that a smooth endomorphism fixing the real character kernel fixes the kernel of the character differential. If $`x`$ belongs to the tangent kernel, then the one-parameter subgroup $`t\mapsto\exp(tx)`$ lies in the real character kernel by naturality of the exponential. Differentiating its pointwise fixation at $`t=0`$ yields the assertion.
