---
id: unitary_shimura.radial_lie_exponential_differential
title: The radial differential of the Lie exponential
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.lie_group_exponential
- unitary_shimura.maximal_compact_rotation_subgroup
- unitary_shimura.compact_rotation_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponentialPower
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RadialLieExponentialDifferential
  declarations:
  - Langlands.RealCoveringGroups.contMDiff_lieGroupExp
  - Langlands.RealCoveringGroups.lieGroupExp_natCast_smul
  - Langlands.RealCoveringGroups.lieAdjoint_lieGroupExp_smul_self
  - Langlands.RealCoveringGroups.pairing_mfderiv_left_translate_pow
  - Langlands.RealCoveringGroups.pairing_mfderiv_left_translate_lieGroupExp
verification:
  alignment: pending
---

# The radial differential of the Lie exponential

Let $`G`$ be a finite-dimensional real Lie group and write
$`\mathfrak g=\mathrm{Lie}(G)`$. For a curve
$`c\colon\mathbb R\to G`$ differentiable at zero, define its left-translated tangent at zero
by

$$
\lambda(c)=\left.\frac{d}{dt}\right|_{t=0}\bigl(c(0)^{-1}c(t)\bigr)
\in\mathfrak g.
$$

A real bilinear form $`B`$ on $`\mathfrak g`$ is adjoint-invariant if
$`B(\mathrm{Ad}(g)X,\mathrm{Ad}(g)Y)=B(X,Y)`$ for every
$`g\in G`$ and $`X,Y\in\mathfrak g`$.

**Lemma.** Let $`B`$ be adjoint-invariant, and let $`c`$ be a smooth
curve with $`c(0)=g`$. For every $`X\in\mathfrak g`$ fixed by
$`\mathrm{Ad}(g^{-1})`$ and every $`n\geq0`$,

$$
B(X,\lambda(c^n))=nB(X,\lambda(c)),
$$

where $`c^n(t)=c(t)^n`$.

**Proof.** Write $`r_n(t)=g^{-n}c(t)^n`$. Then

$$
r_{n+1}(t)=g^{-1}r_n(t)g\thinspace r_1(t).
$$

Both factors on the right pass through the identity at zero.
Differentiation gives
$`r_{n+1}'(0)=\mathrm{Ad}(g^{-1})r_n'(0)+r_1'(0)`$.
Adjoint invariance and $`\mathrm{Ad}(g^{-1})X=X`$ imply
$`B(X,r_{n+1}'(0))=B(X,r_n'(0))+B(X,r_1'(0))`$.
Since $`r_0`$ is constant, induction proves the formula. $`\square`$

**Proposition.** For every adjoint-invariant real bilinear form
$`B`$ on $`\mathfrak g`$ and every $`X,Y\in\mathfrak g`$,

$$
B\negthinspace\left(X,\lambda\bigl(t\mapsto\exp(X+tY)\bigr)\right)=B(X,Y).
$$

**Proof.** For $`s\in\mathbb R`$, put
$`V(s)=\lambda(t\mapsto\exp(sX+tY))`$. The map $`V`$ is continuous
at zero. Indeed, the smooth two-variable map
$`(s,t)\mapsto\exp(-sX)\exp(sX+tY)`$ takes the value $`1`$ at
every $`(s,0)`$. In an identity chart, its partial derivative in
the second argument at $`(s,0)`$ depends continuously on $`s`$ near
zero. Moreover, $`V(0)=Y`$.

For a positive integer $`n`$, let $`c_n(t)=\exp((X+tY)/n)`$.
Since $`\mathrm{Ad}(\exp(-X/n))X=X`$, the lemma applies to
$`c_n`$. The equalities $`c_n(t)^n=\exp(X+tY)`$ and
$`\lambda(c_n)=V(1/n)/n`$ give

$$
B(X,V(1))=nB(X,V(1/n)/n)=B(X,V(1/n)).
$$

Letting $`n`$ tend to infinity yields $`B(X,V(1))=B(X,Y)`$.
$`\square`$
