---
id: unitary_shimura.spherical_casimir_obstruction
title: The spherical Casimir obstruction to positivity
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.invariant_hermitian_forms
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCasimirObstruction
  declarations:
  - Langlands.RealCoveringGroups.cartanSignedQuadraticElement
  - Langlands.RealCoveringGroups.exists_negative_cartan_direction_of_positive_quadraticElement
verification:
  alignment: pending
---

# The spherical Casimir obstruction to positivity

Let $X_i$ and $Y_j$ be finite families in a real Lie algebra.
In its real universal enveloping algebra, write
$\Omega=\sum_jY_j^2-\sum_iX_i^2$.
If the $X_i$ and $Y_j$ constitute an orthonormal basis adapted to a
Cartan decomposition with respect to the negative and positive parts
of the invariant form, then $\Omega$ is the quadratic Casimir element
for that form.

**Proposition.** Let $V$ carry an invariant Hermitian form $B$.
Suppose $B(v,v)>0$, that every $X_i$ annihilates $v$, and that
$\Omega v=a v$ for a real $a>0$. Then $B(Y_jv,Y_jv)<0$ for some $j$.

**Proof.** Infinitesimal invariance gives
$B(v,Y_j^2v)=-B(Y_jv,Y_jv)$ for each $j$. Hence
$a B(v,v)=-\sum_j B(Y_jv,Y_jv)>0$. At least one term
$B(Y_jv,Y_jv)$ is negative. $\square$

[Vogan, Lemma 12.6 and proof of Proposition 13.11](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf)
