---
id: tori.cocharacter_neg_one_exponential
title: The value at minus one of an algebraic cocharacter
kind: theorem
status: staged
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
  verdict: The source and target are the existing real group schemes. Their original complex-valued points and Laurent regular functions construct the complex one-parameter subgroup. The original algebraic coroot and its differential must still be identified separately in the full root-rotation theorem.
verification: {}
---

# The value at minus one of an algebraic cocharacter

**Source in ABPTV.** This is an algebraic ingredient of the diagonal comparison preceding (4.7), and of its evaluation at minus one, p. 711. It is not a separately numbered result of the paper.

Let \(n\) be a nonnegative integer and let \(\lambda:\mathbb G_{m,\mathbb R}\to\mathrm{GL}_{n,\mathbb R}\) be a homomorphism of algebraic groups. Let \(\lambda_{\mathbb R}:\mathbb R^\times\to\mathrm{GL}_n(\mathbb R)\) be its homomorphism on the original real points. Write \(\iota:\mathbb R\hookrightarrow\mathbb C\) for the standard embedding, and put \(V=\mathbb C^n\). Let \(R_\lambda:\mathbb R^\times\to\mathrm{GL}_{\mathbb C}(V)\) be the standard action obtained by applying \(\iota\) to the matrix entries of \(\lambda_{\mathbb R}\). Put \(C_\lambda(t)=R_\lambda(e^t)\), regarded as a complex linear endomorphism of the original \(V\), for \(t\in\mathbb R\).

**Theorem goal.** The curve \(C_\lambda\) is differentiable. If \(D_\lambda=C_\lambda'(0)\), then
\[
R_\lambda(-1)=\exp(i\pi D_\lambda)
\]
as complex linear endomorphisms of the original \(V\).

**Proof.** Evaluate the same algebraic cocharacter on its original complex-valued points. Its matrix entries are Laurent polynomials with real coefficients, evaluated on \(\mathbb C^\times\). Consequently
\[
F(z)=\lambda_{\mathbb C}(e^z),\qquad z\in\mathbb C,
\]
is holomorphic and satisfies \(F(z+w)=F(z)F(w)\) and \(F(0)=I\). Restriction to real parameters gives the original \(C_\lambda\). Restriction to imaginary parameters gives the smooth one-parameter subgroup \(t\mapsto F(it)\), whose derivative at zero is \(iD_\lambda\). The endomorphism exponential theorem yields \(F(it)=\exp(itD_\lambda)\). At \(t=\pi\), the equality \(e^{i\pi}=-1\) and compatibility of the original real and complex points give the stated formula. \(\square\)

No smooth rank-one homomorphism is assumed algebraic in this assertion. The theorem concerns the existing algebraic cocharacter itself. Construction of the original root coroot and its identification with the actual Lie coroot remain separate obligations.
