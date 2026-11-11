---
id: tori.cocharacter_real_points
title: Cocharacters are determined by their positive real values
kind: theorem
status: proved
primary_topic: AlgebraicGroups.Tori
topics:
- AlgebraicGroups.Tori
uses:
- affine_group_schemes.multiplicative_group_scheme
- tori.character_and_cocharacter_lattices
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
  - LanglandsLean.AlgebraicGroups.Tori.CocharacterRealPoints
  declarations:
  - Langlands.Tori.gmRealPoint
  - Langlands.Tori.gmRealPoint_appTop_eq_eval
  - Langlands.Tori.laurentPolynomial_eq_zero_of_eval_pos
  - Langlands.Tori.gm_hom_ext_of_pos
  - Langlands.Tori.cocharacter_ext_of_pos
  - Langlands.Tori.cocharacter_neg_one_eq_of_pos
tags:
- cocharacters
- real-points
---

# Cocharacters are determined by their positive real values

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 4, p. 711, identifies the restriction of a rank-one homomorphism to the diagonal torus with the coroot cocharacter before evaluating that identity at $-1$ in equation (4.7). The assertion below is an auxiliary algebraic separation lemma for that passage; it is not a separately stated theorem of ABPTV. It does not construct the rank-one homomorphism or the coroot cocharacter.

**Definition.** Let $\mathbb G_{m,\mathbb R}=\operatorname{Spec}\mathbb R[T,T^{-1}]$ be the existing multiplicative group scheme. For every $x\in\mathbb R^\times$, let $[x]\colon\operatorname{Spec}\mathbb R\to\mathbb G_{m,\mathbb R}$ be the real point induced by the evaluation homomorphism
$$
\mathbb R[T,T^{-1}]\longrightarrow\mathbb R,\qquad P\longmapsto P(x).
$$

**Lemma.** If two Laurent polynomials $P,Q\in\mathbb R[T,T^{-1}]$ satisfy $P(x)=Q(x)$ for every positive real number $x$, then $P=Q$.

**Proof.** Choose an integer $n\geq0$ such that $T^n(P-Q)$ is a polynomial. This polynomial vanishes at every positive real number, so it is zero: a nonzero real polynomial has only finitely many roots. Since $T^n$ is invertible in the Laurent polynomial ring, $P-Q=0$. $\square$

**Theorem.** Let $H$ be an affine real scheme, and let $f,g\colon\mathbb G_{m,\mathbb R}\to H$ be scheme morphisms. Suppose that $f\circ[x]=g\circ[x]$ for every $x\in\mathbb R^\times$ with $x>0$. Then $f=g$.

**Proof.** For every global regular function $a$ on $H$, the Laurent polynomials $f^*a$ and $g^*a$ have the same values at every positive real number. The preceding lemma gives $f^*a=g^*a$. Therefore the homomorphisms on global sections induced by $f$ and $g$ coincide. Since $H$ is affine, the morphisms themselves coincide. $\square$

**Corollary.** Let $H$ be an affine group scheme over $\mathbb R$, and let $\lambda,\mu\colon\mathbb G_{m,\mathbb R}\to H$ be cocharacters, namely homomorphisms of group schemes. If $\lambda(x)=\mu(x)$ for every positive real number $x$, then $\lambda=\mu$. In particular, $\lambda(-1)=\mu(-1)$.

**Proof.** Apply the theorem to the underlying morphisms of schemes. Evaluation of the resulting equality at the real point $[-1]$ gives the last assertion. $\square$

**Remark.** Equality on positive real points alone does not determine an arbitrary smooth group homomorphism on all real points of $\mathbb G_m$. The theorem uses algebraicity through regular functions. Its application to the normalized root homomorphism requires the separate construction of that algebraic homomorphism and identification of its positive diagonal restriction.
