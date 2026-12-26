---
id: unitary_shimura.logarithmic_energy_variation
title: First variation of the logarithmic energy
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.radial_lie_exponential_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.EnergyMinimizingExponentialProduct
  declarations:
  - Langlands.RealCoveringGroups.exists_lieGroupExp_localDiffeomorph
  - Langlands.RealCoveringGroups.hasDerivAt_logarithmic_energy
  - Langlands.RealCoveringGroups.hasDerivAt_local_logarithmic_energy
verification:
  alignment: pending
---

# First variation of the logarithmic energy

Let $`G`$ be a finite-dimensional real Lie group with Lie algebra
$`\mathfrak g`$. Let $`B`$ be a symmetric adjoint-invariant real bilinear form
on $`\mathfrak g`$ and set $`Q(X)=B(X,X)`$.

**Proposition.** Let $`u\colon\mathbb R\to\mathfrak g`$ be differentiable
at zero, with $`u(0)=X`$. Then

$$
(Q\circ u)'(0)=2B\bigl(X,\lambda(\exp\circ u)\bigr),
$$

where $`\lambda`$ is the
[[node:unitary_shimura.radial_lie_exponential_differential|left-translated tangent at zero]].

**Proof.** Bilinearity and symmetry give
$`(Q\circ u)'(0)=2B(X,u'(0))`$. The curve $`a(t)=X+t u'(0)`$ has the
same value and tangent as $`u`$ at zero. The chain rule applied to
$`Z\mapsto\exp(-X)\exp Z`$ gives
$`\lambda(\exp\circ u)=\lambda(\exp\circ a)`$. The radial differential
identity gives $`B(X,\lambda(\exp\circ a))=B(X,u'(0))`$.
$`\square`$

**Corollary.** There exist open neighborhoods $`U`$ of zero in $`\mathfrak g`$
and $`V`$ of the identity in $`G`$ such that $`\exp\colon U\to V`$ is a smooth
diffeomorphism. For any such neighborhoods, write $`\log\colon V\to U`$
for the inverse. If $`p`$ is a curve in $`G`$ differentiable at zero with
$`p(0)=\exp X`$ for $`X\in U`$, then

$$
\left.\frac{d}{dt}\right|_{t=0}Q(\log p(t))=2B(X,\lambda(p)).
$$

**Proof.** The local diffeomorphism follows from the inverse function
theorem because $`d\exp_0`$ is the identity. Since $`V`$ is open,
$`u(t)=\log p(t)`$ is defined near zero and is differentiable at zero
with $`u(0)=X`$. The equality $`\exp u(t)=p(t)`$ near zero permits the
application of the proposition. $`\square`$
