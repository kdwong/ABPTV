---
id: tori.cocharacter_differential
title: Algebraic cocharacters are determined by their real differential
kind: theorem
status: proved
primary_topic: AlgebraicGroups.Tori
topics:
- AlgebraicGroups.Tori
uses:
- tori.cocharacter_real_points
- unitary_shimura.one_parameter_subgroups
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 4, p. 711, the diagonal cocharacter identity preceding equation (4.7)
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.Tori.CocharacterDifferential
  declarations:
  - Langlands.Tori.gmRealPoint_mul
  - Langlands.Tori.gmRealPoint_one
  - Langlands.Tori.gmRealPointHom
  - Langlands.Tori.cocharacterRealMap
  - Langlands.Tori.cocharacterRealMap_apply
  - Langlands.Tori.cocharacter_ext_of_mfderiv_eq
  - Langlands.Tori.cocharacter_neg_one_eq_of_mfderiv_eq
  - Langlands.Tori.cocharacter_ext_of_mfderiv_apply_eq
---

# Algebraic cocharacters are determined by their real differential

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 4, p. 711, identifies the restriction of the algebraic rank-one homomorphism to the diagonal torus with the coroot cocharacter before equation (4.7). The theorem below supplies an auxiliary uniqueness argument for actual algebraic cocharacters. It is not separately stated in ABPTV and does not construct an algebraic rank-one homomorphism.

Let $H$ be an affine real group scheme. Let $H(\mathbb R)$ denote its original group of real points, and suppose its original group law is equipped with a supplied Hausdorff real Lie group topology and smooth structure without boundary. Give $\mathbb R^\times$ its usual Lie group structure as an open submanifold of $\mathbb R$.

**Definition.** For a cocharacter $\lambda\colon\mathbb G_{m,\mathbb R}\to H$, let $\lambda_{\mathbb R}\colon\mathbb R^\times\to H(\mathbb R)$ be the map obtained by composing the actual real point $[x]$ with $\lambda$. Here $[x]$ is induced by Laurent-polynomial evaluation at $x$.

**Lemma.** The map $x\mapsto[x]$ preserves multiplication and identity, and $\lambda_{\mathbb R}$ is a group homomorphism.

**Proof.** Under the original defining identification of the functor of points of $\mathbb G_m$, multiplication is the convolution product induced by $T\mapsto T\otimes T$. Evaluation at $xy$ is therefore the product of evaluation at $x$ and evaluation at $y$. The identity follows from this multiplication formula, or from the counit $T\mapsto1$. Composition with a morphism of group schemes preserves these identities. $\square$

**Theorem.** Let $\lambda,\mu\colon\mathbb G_{m,\mathbb R}\to H$ be cocharacters. Suppose their actual real-point maps $\lambda_{\mathbb R}$ and $\mu_{\mathbb R}$ are smooth for the specified Lie group structures. If
$$
d\lambda_{\mathbb R}|_1=d\mu_{\mathbb R}|_1,
$$
then $\lambda=\mu$. In particular, $\lambda(-1)=\mu(-1)$.

It is sufficient to assume equality of the two differentials on the tangent vector $1\in T_1\mathbb R^\times=\mathbb R$.

**Proof.** The curves $t\mapsto\lambda_{\mathbb R}(e^t)$ and $t\mapsto\mu_{\mathbb R}(e^t)$ are smooth one-parameter subgroups by the preceding lemma. The chain rule and the assumed equality of differentials imply that their tangent vectors at zero agree. Uniqueness of smooth one-parameter subgroups implies equality of the curves. Every positive real number is $e^t$ for some real $t$, so the cocharacters agree at every positive real point. Apply the algebraic separation theorem of [[node:tori.cocharacter_real_points|cocharacters are determined by their positive real values]] to obtain equality as morphisms of group schemes, and evaluate at $-1$. Finally, a real linear map with domain $\mathbb R$ is determined by its value at $1$, which proves the last assertion. $\square$

**Remark.** Smoothness concerns the actual real-point maps in the specified target atlas. A general theorem deriving this smoothness from algebraicity is a separate comparison result; it is not included among the conclusions above.
