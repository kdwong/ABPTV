---
id: unitary_shimura.algebraic_adjoint_differential
title: Differentiating the real algebraic adjoint action
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.algebraic_cartan_lie_comparison
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointDifferential
  declarations:
  - Langlands.RealCoveringGroups.hasDerivAt_realPoints_lieAdjoint_exp
  - Langlands.RealCoveringGroups.homLieDifferential_eq_of_realAdjoint_intertwining
verification:
  alignment: pending
---

# Differentiating the real algebraic adjoint action

**Proposition.** Let $`G`$ be a smooth affine real algebraic group with
real tangent Lie algebra $`\mathfrak g`$. For all $`Z,X\in\mathfrak g`$,
the derivative at $`t=0`$ of
$`t\mapsto\mathrm{Ad}(\exp(tZ))X`$ is $`[Z,X]`$.

**Proof.** A faithful matrix realization of $`G`$ by a closed immersion
induces an injective continuous homomorphism on real points. This
homomorphism is smooth and its differential is injective. In the
matrix realization the adjoint action is conjugation, whose derivative
along the exponential is the commutator with the differential of $`Z`$.
The derivative formula for a smooth matrix representation with injective
differential transports this commutator to the bracket in $`\mathfrak g`$.
$`\square`$

**Corollary.** Let $`Q,G,H`$ be smooth affine real algebraic groups and let
$`f:Q(\mathbb R)\to G(\mathbb R)`$ and $`g:Q(\mathbb R)\to H(\mathbb R)`$
be smooth homomorphisms. Let $`e:\mathfrak g\to\mathfrak h`$ be a Lie
algebra isomorphism, where $`\mathfrak h`$ has zero center. If
$`e\circ\mathrm{Ad}(f(q))=\mathrm{Ad}(g(q))\circ e`$ for every
$`q\in Q(\mathbb R)`$, then $`dg=e\circ df`$.

**Proof.** For $`Z\in\mathrm{Lie}(Q(\mathbb R))`$, differentiate the
adjoint identity along $`q=\exp(tZ)`$ at $`t=0`$. Naturality of the
exponential and the preceding proposition give
$`e[df(Z),X]=[dg(Z),e(X)]`$ for every $`X\in\mathfrak g`$. Since $`e`$
preserves brackets and is surjective, $`dg(Z)-e(df(Z))`$ is central in
$`\mathfrak h`$. Hence it vanishes. $`\square`$
