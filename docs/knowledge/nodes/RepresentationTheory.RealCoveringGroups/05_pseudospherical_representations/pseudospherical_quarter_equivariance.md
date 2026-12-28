---
id: unitary_shimura.pseudospherical_quarter_equivariance
title: Equivariance of the prescribed action under quarter rotations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_linear_action
- unitary_shimura.pseudospherical_quarter_transport
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, pp. 716-718
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalQuarterOperator
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalQuarterEquivariance
  declarations:
  - Langlands.RealCoveringGroups.pseudosphericalQuarterOperator
  - Langlands.RealCoveringGroups.pseudosphericalEndpointOperator_eq_half_smul_of_square_eq_kernel
  - Langlands.RealCoveringGroups.pseudosphericalQuarterOperator_mul_endpoint
  - Langlands.RealCoveringGroups.sub_eq_commutator_of_quarter_intertwining
  - Langlands.RealCoveringGroups.lieAdjoint_compactRootVector_of_conj
  - Langlands.RealCoveringGroups.pseudosphericalLinearAction_quarter_equivariant
  - Langlands.RealCoveringGroups.pseudosphericalLinearAction_quarter_bracket
verification:
  alignment: pending
---

# Equivariance of the prescribed action under quarter rotations

**Definition.** Retain the hypotheses of the
[[node:unitary_shimura.pseudospherical_linear_action|prescribed linear action]]
and the faithful smooth realization and rank-one homomorphisms of the
[[node:unitary_shimura.pseudospherical_quarter_transport|quarter-rotation comparison]].
Let $`\delta`$ be genuine and pseudospherical, let $`D`$ be the prescribed
linear action, and write $`T_\alpha=D(z_\alpha)`$ and
$`q_\alpha=\gamma_\alpha(\pi/2)`$. Define the quarter operator
$`U_\alpha=1+2T_\alpha`$.

**Proposition.** For every root $`\alpha`$ and every
$`X\in\mathrm{Lie}(\widetilde K)`$,

$$
U_\alpha D(X)
=D(\mathrm{Ad}(q_\alpha)X)U_\alpha.
$$

**Proof.** Fix a root $`\alpha`$ and put $`m=m_\alpha=q_\alpha^2`$.
For each lifted Cartan element $`n`$, conjugation by $`n`$ preserves or
reverses the parameter of $`\gamma_\alpha`$. Consequently
$`q_\alpha n q_\alpha^{-1}=n`$ in the first case and
$`q_\alpha n q_\alpha^{-1}=mn`$ in the second case.

If $`m^2=1`$, the pseudospherical condition gives $`\delta(m)=1`$ and
$`U_\alpha=1`$. Thus $`U_\alpha`$ intertwines $`\delta(n)`$ with the action
of its conjugate by $`q_\alpha`$. If $`m^2`$ is the nonidentity covering
element, put $`S=\delta(m)`$. Then $`S^2=-1`$, $`T_\alpha=S/2`$, and
$`U_\alpha=1+S`$. In the parameter-preserving case, $`\delta(n)`$
commutes with $`S`$. In the parameter-reversing case, $`\delta(n)`$
anticommutes with $`S`$, and

$$
(1+S)\delta(n)=S\delta(n)(1+S).
$$

Thus the same intertwining identity holds in both cases.

Conjugation by $`q_\alpha`$ sends $`\gamma_\beta`$ to the rotation of
the reflected root, with a possible reversal of parameter. The
differential of this equality gives the same signed transport on
$`z_\beta`$, and evaluation at $`\pi`$ gives the corresponding equality
on the endpoints. Subtracting the intertwining relation for the
inverse endpoint from the relation for the endpoint gives the stated
identity for $`X=z_\beta`$. The positive-root basis gives the identity
for every $`X`$. $`\square`$

**Lemma.** Let $`S,Y,Y_+,Y_-`$ be complex endomorphisms. If $`S^2=-1`$,
$`(1+S)Y=Y_+(1+S)`$, and $`(1+S)Y_-=Y(1+S)`$, then
$`[S,Y]=Y_+-Y_-`$.

**Proof.** Multiplying the first intertwining equality on the right by
$`1-S`$ gives $`(1+S)Y(1-S)=2Y_+`$. Multiplying the second on the left
by $`1-S`$ gives $`(1-S)Y(1+S)=2Y_-`$. Subtracting these equalities and
expanding their left-hand sides gives $`2[S,Y]=2(Y_+-Y_-)`$. $`\square`$

**Corollary.** Write $`Q_\alpha=\mathrm{Ad}(q_\alpha)`$ on
$`\mathrm{Lie}(\widetilde K)`$. If $`m_\alpha^2=1`$, then
$`T_\alpha=0`$ and $`D(Q_\alpha X)=D(X)`$ for every $`X`$. If
$`m_\alpha^2`$ is the nonidentity covering element, then for every $`X`$
one has

$$
[T_\alpha,D(X)]
=\tfrac12\bigl(D(Q_\alpha X)-D(Q_\alpha^{-1}X)\bigr).
$$

**Proof.** In the first case $`U_\alpha=1`$, and the assertion follows
from the equivariance identity. In the second case apply the preceding
lemma with $`S=\delta(m_\alpha)`$, $`Y=D(X)`$, and
$`Y_\pm=D(Q_\alpha^{\pm1}X)`$. The two intertwining equalities are the
equivariance identities at $`X`$ and $`Q_\alpha^{-1}X`$. Since
$`T_\alpha=S/2`$, the desired commutator is half the resulting difference.
$`\square`$

**Remark.** For a metaplectic root, the required bracket identity at
$`z_\alpha`$ is equivalent to

$$
D\bigl((Q_\alpha-Q_\alpha^{-1})X-2[z_\alpha,X]\bigr)=0
\qquad\text{for every }X\in\mathrm{Lie}(\widetilde K).
$$

For an involutive endpoint, the required identity is
$`D([z_\alpha,X])=0`$. Quarter-rotation invariance proves this last
identity whenever $`[z_\alpha,X]`$ belongs to the image of
$`Q_\alpha-1`$.
