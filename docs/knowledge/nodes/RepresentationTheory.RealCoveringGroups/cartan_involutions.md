---
id: unitary_shimura.cartan_involutions
title: "Cartan involutions and the actual differential at the identity"
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolution
  declarations:
    - Langlands.RealCoveringGroups.cartanForm
    - Langlands.RealCoveringGroups.IsCartanInvolution
    - Langlands.RealCoveringGroups.cartanForm_isSymm
    - Langlands.RealCoveringGroups.IsGroupCartanInvolution
    - Langlands.RealCoveringGroups.mfderiv_one_involutive
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701; Definition 4.1, p. 709; discussion following (4.3),
      p. 710
generality:
  reviewed: true
  prompt: "Does the Killing-form condition retain its real semisimple scope and use the actual differential for a Lie group?"
  verdict: "Both conditions are stated for finite-dimensional real semisimple Lie algebras. The group condition uses the existing tangent Lie algebra and the derivative of the actual smooth group automorphism. No assertion is made for reductive Lie algebras with nonzero center."
tags:
  - unitary-shimura
  - abptv
  - cartan-involution
---

# Cartan involutions and the actual differential at the identity

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701; [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 709; discussion following (4.3), p. 710. The paper chooses a Cartan involution and uses its differential. This entry supplies the standard Killing-form definition in its stated semisimple scope; that definition is not asserted here for a reductive Lie algebra with nonzero center.

Let $\mathfrak g_0$ be a finite-dimensional real semisimple Lie algebra.
Write $\kappa(X,Y)=\operatorname{tr}(\operatorname{ad}(X)\operatorname{ad}(Y))$
for its Killing form.

**Definition.** A Lie algebra automorphism $\vartheta$ of $\mathfrak g_0$
is a **Cartan involution** if $\vartheta^2=\operatorname{id}$ and the
bilinear form
$$
B_\vartheta(X,Y)=-\kappa(X,\vartheta Y)
$$
is positive definite. Thus $B_\vartheta(X,X)>0$ for every nonzero $X$.

**Lemma.** If $\vartheta$ is an involutive Lie algebra automorphism, then
$B_\vartheta$ is symmetric.

**Proof.** Every Lie algebra automorphism preserves the Killing form.
Consequently,
$$
\kappa(Y,\vartheta X)
=\kappa(\vartheta Y,\vartheta^2X)
=\kappa(\vartheta Y,X)
=\kappa(X,\vartheta Y).
$$
Multiplying by $-1$ proves the assertion. $\square$

Let $G$ be a finite-dimensional smooth real Lie group whose real Lie
algebra $\mathfrak g_0=\operatorname{Lie}(G)$ is semisimple. Here the Lie
algebra is the actual tangent space at the identity, with the bracket
defined by left-invariant vector fields.

**Definition.** A group automorphism $\theta:G\to G$ is a **Cartan
involution** if $\theta$ is smooth, $\theta^2=\operatorname{id}$, and
$$
-\kappa(X,d\theta_1X)>0
\qquad\text{for every nonzero }X\in\operatorname{Lie}(G).
$$
The notation $d\theta_1$ denotes the derivative of this very automorphism
at the identity; it is not an independently specified linear map.

**Lemma.** If a smooth group automorphism $\theta$ is involutive, then
$d\theta_1$ is involutive.

**Proof.** A group automorphism fixes the identity. Differentiating
$\theta\circ\theta=\operatorname{id}$ there and applying the chain rule
gives $d\theta_1\circ d\theta_1=\operatorname{id}$. $\square$

The stated group condition uses the Killing form of the existing tangent
Lie algebra. The general theorem that the differential of a smooth group
homomorphism preserves its Lie bracket is a separate comparison theorem;
no equivalence with the Lie-algebra predicate is asserted here without
that comparison. These Killing-form definitions are in the semisimple
setting and do not define Cartan involutions for reductive algebras with
nonzero center. Existence of a Cartan involution, compactness of its fixed
subgroup, and a Lie structure on the real points of an algebraic group
remain separate assertions.
