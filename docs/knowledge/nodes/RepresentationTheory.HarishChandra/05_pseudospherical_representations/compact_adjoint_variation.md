---
id: unitary_shimura.compact_adjoint_variation
title: First variation of the adjoint action
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.long_root_compact_adjoint
- unitary_shimura.lie_group_exponential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.CompactAdjointVariation
  declarations:
  - Langlands.RealCoveringGroups.continuous_lieAdjoint_and_hasDerivAt_of_injective_differential
verification:
  alignment: pending
---

# First variation of the adjoint action

**Proposition.** Let $`K`$ be a finite-dimensional real Lie group with
Lie algebra $`\mathfrak k`$. Suppose that $`A`$ is a real Banach algebra
and that $`\rho\colon K\to A^\times`$ is a smooth homomorphism with
injective identity differential $`d\rho_1`$. Then each adjoint orbit map
$`k\mapsto\mathrm{Ad}(k)X`$ is continuous and

$$
\left.\frac{d}{dt}\right|_{t=0}
\mathrm{Ad}(\exp(tZ))X=[Z,X]
\qquad (X,Z\in\mathfrak k).
$$

**Proof.** Identify the tangent Lie algebra of $`A^\times`$ with $`A`$
with its commutator bracket. The image of $`d\rho_1`$ is
finite-dimensional, hence admits a continuous linear complement by
the Hahn–Banach theorem. The map $`d\rho_1`$ thus has a continuous linear
left inverse. The equality

$$
d\rho_1(\mathrm{Ad}(k)X)=
\rho(k)d\rho_1(X)\rho(k)^{-1}
$$

gives continuity after composition with that inverse. Taking
$`k=\exp(tZ)`$ and differentiating the two algebra exponentials
gives the commutator of $`d\rho_1(Z)`$ and $`d\rho_1(X)`$. The
identity differential preserves the bracket, so the left inverse
gives the stated derivative. $`\square`$
