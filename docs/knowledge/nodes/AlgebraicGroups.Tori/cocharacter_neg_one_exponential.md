---
id: tori.cocharacter_neg_one_exponential
title: The value at minus one of an algebraic cocharacter
kind: theorem
status: proved
primary_topic: AlgebraicGroups.Tori
topics:
- AlgebraicGroups.Tori
uses:
- tori.cocharacter_differential
- affine_group_schemes.real_points_linear_representation
- unitary_shimura.linear_rank_one_integration
- unitary_shimura.affine_rank_one_integration
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: The diagonal coroot comparison preceding (4.7), and its evaluation at minus one, p. 711
generality:
  reviewed: true
  prompt: Is the value at minus one deduced from the original algebraic cocharacter, without assuming a complex continuation, an imaginary differential formula, or a negative-parameter value?
  verdict: The checked theorem takes only the original algebraic cocharacter and the matrix dimension. Its complex-point homomorphism and common Laurent coordinates are constructed; differentiability and the value at minus one are conclusions. The original algebraic coroot and its differential must still be identified separately in the full root-rotation theorem.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.Tori.CocharacterComplexPoints
  - LanglandsLean.AlgebraicGroups.Tori.CocharacterNegativeExponential
  declarations:
  - Langlands.Tori.exists_complex_generalLinear_cocharacter_points
  - Langlands.Tori.generalLinear_cocharacter_neg_one_eq_exp_deriv
---

# The value at minus one of an algebraic cocharacter

**Source in ABPTV.** This is an algebraic ingredient of the diagonal comparison preceding (4.7), and of its evaluation at minus one, p. 711. It is not a separately numbered result of the paper.

Let $`n`$ be a nonnegative integer and let $`\lambda:\mathbb G_{m,\mathbb R}\to\mathrm{GL}_{n,\mathbb R}`$ be a homomorphism of algebraic groups. Let $`\lambda_{\mathbb R}:\mathbb R^\times\to\mathrm{GL}_n(\mathbb R)`$ be its homomorphism on the original real points. Write $`\iota:\mathbb R\hookrightarrow\mathbb C`$ for the standard embedding, and put $`V=\mathbb C^n`$. Let $`R_\lambda:\mathbb R^\times\to\mathrm{GL}_{\mathbb C}(V)`$ be the standard action obtained by applying $`\iota`$ to the matrix entries of $`\lambda_{\mathbb R}`$. Put $`C_\lambda(t)=R_\lambda(e^t)`$, regarded as a complex linear endomorphism of the original $`V`$, for $`t\in\mathbb R`$.

**Lemma.** There exist a group homomorphism $`L:\mathbb C^\times\to\mathrm{GL}_n(\mathbb C)`$ and Laurent polynomials $`p_{ij}\in\mathbb R[T,T^{-1}]`$, for $`1\leq i,j\leq n`$, such that

$$
L(z)_{ij}=p_{ij}(z)\quad(z\in\mathbb C^\times),\qquad
\lambda_{\mathbb R}(x)_{ij}=p_{ij}(x)\quad(x\in\mathbb R^\times).
$$

**Proof.** Evaluate the same morphism of real group schemes on its original complex-valued points. Laurent evaluation defines the complex points of the existing multiplicative group. The original group law makes this evaluation multiplicative. Composition with $`\lambda`$ and the existing identification of general-linear points with invertible matrices defines $`L`$. Pull back the regular matrix-coordinate functions along $`\lambda`$. The resulting Laurent polynomials give both displayed formulas by naturality of global sections. $`\square`$

**Theorem.** The curve $`C_\lambda`$ is differentiable. If $`D_\lambda=C_\lambda'(0)`$, then

$$
R_\lambda(-1)=\exp(i\pi D_\lambda)
$$

as complex linear endomorphisms of the original $`V`$.

**Proof.** Apply the preceding lemma and regard $`L(z)`$ as an endomorphism of $`V`$. For each Laurent polynomial $`p`$, there is a complex number $`d_p`$ such that, for every $`c\in\mathbb C`$,

$$
\left.\frac{d}{dt}\right|_{t=0}p(e^{ct})=c\thinspace d_p.
$$

Indeed, for the monomial $`p(T)=aT^m`$, with $`a\in\mathbb R`$ and $`m\in\mathbb Z`$, the derivative is $`cam`$; the assertion is preserved under addition. Applying this calculation to all matrix entries and then the standard complex linear action gives an endomorphism $`D`$ such that the curve

$$
F_c(t)=L(e^{ct}),\qquad t\in\mathbb R,
$$

has derivative $`cD`$ at zero for every $`c\in\mathbb C`$. Since $`L`$ is a homomorphism, $`F_c(0)=I`$ and $`F_c(s+t)=F_c(s)F_c(t)`$ for all real $`s,t`$. Differentiation at zero and the group law give differentiability everywhere. The endomorphism exponential theorem therefore gives

$$
F_c(t)=\exp(tcD).
$$

The real-point compatibility in the lemma identifies $`F_1`$ with $`C_\lambda`$, so $`D=D_\lambda`$. Taking $`c=i`$ and $`t=\pi`$, and using $`e^{i\pi}=-1`$, gives the asserted value on the original real points. $`\square`$

No smooth rank-one homomorphism is assumed algebraic in this assertion. The theorem concerns the existing algebraic cocharacter itself. Construction of the original root coroot and its identification with the actual Lie coroot remain separate obligations.
