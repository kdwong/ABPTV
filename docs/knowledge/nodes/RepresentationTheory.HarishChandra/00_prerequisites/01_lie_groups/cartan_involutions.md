---
id: unitary_shimura.cartan_involutions
title: "Cartan involutions and the differential at the identity"
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanInvolution
    - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupDifferential
  declarations:
    - Langlands.RealCoveringGroups.cartanForm
    - Langlands.RealCoveringGroups.IsCartanInvolution
    - Langlands.RealCoveringGroups.cartanForm_isSymm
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
  verdict: "The Killing-form condition concerns a finite-dimensional semisimple real Lie algebra. Involutivity of the differential follows independently from the chain rule."
tags:
  - unitary-shimura
  - abptv
  - cartan-involution
---

# Cartan involutions and the differential at the identity

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701; [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 709; discussion following (4.3), p. 710. The paper uses a Cartan involution and its differential.

Let $`\mathfrak g_0`$ be a finite-dimensional real semisimple Lie algebra.
Write $`\kappa(X,Y)=\mathrm{tr}(\mathrm{ad}(X)\mathrm{ad}(Y))`$
for its Killing form.

**Definition.** A Lie algebra automorphism $`\vartheta`$ of $`\mathfrak g_0`$
is a **Cartan involution** if $`\vartheta^2=\mathrm{id}`$ and the
bilinear form

$$
B_\vartheta(X,Y)=-\kappa(X,\vartheta Y)
$$

is positive definite. Thus $`B_\vartheta(X,X)>0`$ for every nonzero $`X`$.

**Lemma.** If $`\vartheta`$ is an involutive Lie algebra automorphism, then
$`B_\vartheta`$ is symmetric.

**Proof.** Every Lie algebra automorphism preserves the Killing form.
Consequently,

$$
\kappa(Y,\vartheta X)
=\kappa(\vartheta Y,\vartheta^2X)
=\kappa(\vartheta Y,X)
=\kappa(X,\vartheta Y).
$$

Multiplying by $`-1`$ proves the assertion. $`\square`$

**Lemma.** Let $`G`$ be a real Lie group and $`\theta:G\to G`$ a smooth
involutive automorphism. Its differential $`d\theta_1`$ at the identity is
involutive.

**Proof.** Since $`\theta(1)=1`$, the chain rule applied to
$`\theta\circ\theta=\mathrm{id}_G`$ gives
$`d\theta_1\circ d\theta_1=\mathrm{id}_{T_1G}`$. $`\square`$
