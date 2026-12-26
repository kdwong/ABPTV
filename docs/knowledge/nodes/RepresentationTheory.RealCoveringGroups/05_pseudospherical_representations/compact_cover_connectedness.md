---
id: unitary_shimura.compact_cover_connectedness
title: Connectedness of the inverse image of the compact subgroup
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.algebraic_cartan_lie_comparison
- unitary_shimura.root_endpoint_and_weyl_comparisons
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoverConnectedness
  declarations:
  - Langlands.RealCoveringGroups.connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm
  - Langlands.RealCoveringGroups.cartanFixedSubgroup_connectedComponent_of_compact_realForm
verification:
  alignment: pending
---

# Connectedness of the inverse image of the compact subgroup

**Proposition.** Let $`G`$ be a smooth, geometrically connected affine
algebraic group over $`\mathbb R`$. Let $`\vartheta`$ be an algebraic
involution of $`G`$, let $`\theta`$ be its action on $`G(\mathbb R)`$, and set
$`K=G(\mathbb R)^\theta`$. Suppose that the subgroup

$$
U=\lbrace x\in G(\mathbb C)\mid \vartheta(x)=\overline{x}\rbrace
$$

is compact, where the bar denotes complex conjugation. If
$`p\colon\widetilde G\to G(\mathbb R)`$ is a central double cover with
connected total group, then $`p^{-1}(K)`$ is connected.

**Proof.** By the
[[node:unitary_shimura.algebraic_cartan_lie_comparison|faithful realization for the compact real form]],
there is a closed immersion of real algebraic groups into a general
linear group in which $`\theta`$ acts on real points by inverse transpose.
Indeed, the invariant positive form is reduced to the standard form by
conjugation with a real invertible matrix. Conjugation is an algebraic
automorphism of the general linear group, so the new realization is a
closed immersion.

Identify $`G(\mathbb R)`$ with its image in this realization. If $`a`$ is a
positive definite symmetric matrix in $`G(\mathbb R)`$, then $`a^t\in G(\mathbb R)`$
for every $`t\in\mathbb R`$. To see this, diagonalize $`a`$ over $`\mathbb R`$.
Each regular function on the general linear group, evaluated at $`a^t`$,
is a finite linear combination of the functions $`t\mapsto e^{\lambda t}`$
with $`\lambda\in\mathbb R`$. If the regular function vanishes on $`G`$, then
its value at $`a^m`$ vanishes for each integer $`m`$. After collecting terms
with equal $`\lambda`$, the Vandermonde matrix on the distinct positive
numbers $`e^\lambda`$ forces every coefficient to vanish. Hence $`a^t`$
satisfies the defining equations of $`G`$.

For $`g\in G(\mathbb R)`$ put $`d(g)=(g^{\mathsf T}g)^{1/4}`$. The preceding
argument puts $`d(g)`$ in $`G(\mathbb R)`$. The map $`d`$ is continuous by
continuity of the positive square root applied twice. The matrix
$`g(d(g)^2)^{-1}`$ is orthogonal and belongs to $`K`$, and $`d(g)=1`$ for $`g\in K`$.
The [[node:unitary_shimura.root_endpoint_and_weyl_comparisons|lifting criterion for a square polar factor]]
now applies. Explicitly, for $`y\in G(\mathbb R)`$, the square of any lift
of $`y`$ depends only on $`y`$, since the central kernel has order two. Write
$`s(y)`$ for that square. The map $`s`$ is continuous by the covering property.
The map $`x\mapsto x\thinspace s(d(p(x)))^{-1}`$ is a continuous retraction of
$`\widetilde G`$ onto $`p^{-1}(K)`$. Its image is connected. $`\square`$

**Corollary.** Under the hypotheses on $`G`$ and $`\vartheta`$, inclusion
induces a bijection between the connected components of $`K`$ and of
$`G(\mathbb R)`$. In particular, $`K\cap G(\mathbb R)^0=K^0`$.

**Proof.** Let $`r(g)=g(d(g)^2)^{-1}`$. The curve
$`t\mapsto(g^{\mathsf T}g)^{t/4}`$ lies in $`G(\mathbb R)`$ and joins $`1`$
to $`d(g)`$ for $`0\leq t\leq1`$. Thus $`r(g)`$ lies in the component of
$`g`$. The continuous map $`r`$ fixes $`K`$, so any two points of $`K`$ in
the same ambient component belong to the same component in $`K`$.
$`\square`$
