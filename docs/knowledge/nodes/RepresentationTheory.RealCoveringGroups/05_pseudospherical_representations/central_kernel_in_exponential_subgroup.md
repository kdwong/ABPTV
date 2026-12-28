---
id: unitary_shimura.central_kernel_in_exponential_subgroup
title: Locating a central kernel by conjugating its logarithms
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.lie_group_exponential
- unitary_shimura.lie_group_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralKernelInExponentialSubgroup
  declarations:
  - Langlands.RealCoveringGroups.ker_le_of_adjoint_orbits_meet_differential_subspace
verification:
  alignment: pending
---

# Locating a central kernel by conjugating its logarithms

**Proposition.** Let $`q\colon L\to K`$ be a smooth surjective
homomorphism of real Lie groups with central kernel and injective
differential $`d q_1`$. Suppose that the exponential of $`L`$ is
surjective. Let $`W`$ be a linear subspace of $`\mathrm{Lie}(L)`$
whose image $`d q_1(W)`$ meets every adjoint orbit in
$`\mathrm{Lie}(K)`$. If $`R`$ is a subgroup of $`L`$ containing
$`\exp_L(W)`$, then $`\ker q\subseteq R`$.

**Proof.** For $`x\in\ker q`$, choose $`X\in\mathrm{Lie}(L)`$ such
that $`x=\exp_L X`$. There exist $`k\in K`$ and $`Z\in W`$ with
$`\mathrm{Ad}(k)d q_1 X=d q_1 Z`$. Choose $`l\in L`$ with $`q(l)=k`$.
Equivariance of $`d q_1`$ gives $`d q_1(\mathrm{Ad}(l)X)=d q_1 Z`$,
so injectivity gives $`\mathrm{Ad}(l)X=Z`$. Consequently

$$
\exp_L Z=l\exp_L Xl^{-1}=x
$$

by equivariance of the exponential and centrality of $`x`$. Since
$`Z\in W`$, this gives $`x\in R`$. $`\square`$
