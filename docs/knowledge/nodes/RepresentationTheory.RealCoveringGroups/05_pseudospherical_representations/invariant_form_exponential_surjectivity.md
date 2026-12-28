---
id: unitary_shimura.invariant_form_exponential_surjectivity
title: Surjectivity of the exponential for a positive invariant form
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.logarithmic_energy_variation
- unitary_shimura.energy_minimizing_exponential_product
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantFormExponentialSurjectivity
  declarations:
  - Langlands.RealCoveringGroups.exists_lieGroupExp_eq_of_adjointInvariant_form_of_mem_connectedComponent
  - Langlands.RealCoveringGroups.surjective_lieGroupExp_of_adjointInvariant_form
verification:
  alignment: pending
---

# Surjectivity of the exponential for a positive invariant form

**Theorem.** Let $`G`$ be a finite-dimensional real Lie group.
If $`\mathfrak g=\mathrm{Lie}(G)`$ admits a positive definite
symmetric bilinear form $`B`$ invariant under $`\mathrm{Ad}(G)`$,
then the image of $`\exp\colon\mathfrak g\to G`$ is the identity component.

**Proof.** Set $`Q(X)=B(X,X)`$. Choose a norm on $`\mathfrak g`$ and a ball
of radius $`r>0`$ about zero on which $`\exp`$ has a smooth inverse
$`\log`$ on its image. Fix $`g`$ in the identity component. By the
[[node:unitary_shimura.energy_minimizing_exponential_product|minimizing product proposition]],
there are vectors $`X_1,\ldots,X_m`$ of norm less than $`r`$ whose
exponentials have product $`g`$ and whose total energy is minimal among
such products of length $`m`$ with vectors of norm at most $`r`$.

For any adjacent pair $`X,Z`$ in this sequence and any $`Y\in\mathfrak g`$,
put

$$
p(t)=\exp X\exp(tY),
\qquad
q(t)=\exp(-tY)\exp Z .
$$

The product $`p(t)q(t)=\exp X\exp Z`$ is constant. For $`t`$ near zero,
both logarithms lie in the open ball, so the function
$`Q(\log p(t))+Q(\log q(t))`$ has a local minimum at zero. The
left-translated tangents of $`p`$ and $`q`$ at zero are $`Y`$ and
$`-\mathrm{Ad}(\exp(-Z))Y`$, respectively. Since
$`\mathrm{Ad}(\exp(-Z))Z=Z`$, adjoint invariance and the
[[node:unitary_shimura.logarithmic_energy_variation|first variation]]
give

$$
0=2B(X,Y)-2B(Z,Y)=2B(X-Z,Y).
$$

Taking $`Y=X-Z`$ yields $`X=Z`$. If $`m>0`$, all logarithms therefore
equal one vector $`X`$, and $`g=(\exp X)^m=\exp(mX)`$. If $`m=0`$,
then $`g=1=\exp 0`$. Conversely, the path $`t\mapsto\exp(tX)`$ joins
$`1`$ to $`\exp X`$, so every exponential belongs to the identity component.
$`\square`$
