---
id: unitary_shimura.normalized_algebraic_root_family
title: A normalized root family on the algebraic Cartan
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- tori.split_torus_scheme
- unitary_shimura.affine_rank_one_integration
- unitary_shimura.cartan_fixed_differential
- unitary_shimura.lie_group_exponential
- unitary_shimura.normalized_root_rotation_existence
- unitary_shimura.pseudospherical_types
- unitary_shimura.rank_one_cocharacter_existence
- unitary_shimura.rank_one_coroot_comparison
- unitary_shimura.semisimple_root_normalization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedAlgebraicRootFamily
  declarations:
  - Langlands.RealCoveringGroups.exists_normalized_rootFamily_of_algebraicCartan
verification:
  alignment: pending
---

# A normalized root family on the algebraic Cartan

**Proposition.** Let $`G`$ be a real affine algebraic group whose real
points, with their real-point topology, are a finite-dimensional Lie group
with semisimple Lie algebra $`\mathfrak g`$. Let $`\theta`$ be a smooth
involution of $`G(\mathbb R)`$ whose differential is a Cartan involution.
Let $`B\leq G(\mathbb R)`$, and put $`A=B\cap\theta(B)`$,
$`K=G(\mathbb R)^\theta`$, and $`M=A\cap K`$. Suppose that $`A=T(\mathbb R)`$
for a closed algebraic subgroup $`T\leq G`$. Suppose that $`A`$ is a Lie group
in its inherited topology and that its inclusion into $`G(\mathbb R)`$ is
smooth with injective differential and image a split Cartan subalgebra
$`\mathfrak a`$ on which $`d\theta`$ acts as $`-1`$.

Let $`p\colon\widetilde G\to G(\mathbb R)`$ be a central double cover, and
put $`\widetilde K=p^{-1}(K)`$ and $`\widetilde M=p^{-1}(M)`$. Suppose that
$`\widetilde K`$ is a compact finite-dimensional Lie group in its inherited
topology and that $`p|_{\widetilde K}\colon\widetilde K\to G(\mathbb R)`$ is
smooth. Then there exists a
[[node:unitary_shimura.pseudospherical_types|normalized root family]]
$`(\phi_\alpha,\gamma_\alpha)_\alpha`$ on these groups. For every root
$`\alpha`$ of $`\mathfrak a`$ in $`\mathfrak g`$, there exists a smooth
homomorphism $`f_\alpha\colon\mathrm{SL}_2(\mathbb R)\to G(\mathbb R)`$
with differential $`\phi_\alpha`$ and an algebraic cocharacter
$`c_\alpha\colon\mathbb G_m\to T`$ whose differential after inclusion in $`G`$
takes $`1`$ to the Lie coroot $`H_\alpha=\phi_\alpha(\mathrm{diag}(1,-1))`$.

**Proof.** Fix a root $`\alpha`$ and write $`H=\mathrm{diag}(1,-1)`$.
The [[node:unitary_shimura.semisimple_root_normalization|rank-one normalization theorem]]
gives a nonzero Lie homomorphism $`\phi_\alpha`$ carrying $`H`$ to $`H_\alpha`$
and intertwining negative transpose with $`d\theta`$. The
[[node:unitary_shimura.affine_rank_one_integration|integration theorem]]
gives $`f_\alpha`$. The
[[node:unitary_shimura.rank_one_cocharacter_existence|diagonal cocharacter theorem]]
gives an algebraic cocharacter $`d_\alpha`$ of $`G`$ with the same tangent
vector $`H_\alpha`$.

Choose $`Y\in\mathrm{Lie}(A)`$ mapping to $`H_\alpha`$. For each
$`t\in\mathbb R`$, uniqueness of the one-parameter subgroup with derivative
$`H_\alpha`$ gives $`d_\alpha(e^t)=\exp_A(tY)`$ in $`G(\mathbb R)`$. Here the
exponential in $`A`$ is viewed in $`G(\mathbb R)`$ by
[[node:unitary_shimura.lie_group_exponential|naturality]]. Consequently,
$`d_\alpha`$ maps all positive real units into $`T(\mathbb R)`$. To see that
$`d_\alpha`$ factors through $`T`$, pull back its defining ideal along
$`d_\alpha`$. Every resulting Laurent polynomial in $`\mathbb R[X,X^{-1}]`$
vanishes on every positive real unit. Multiplication by a suitable power
of $`X`$ reduces the vanishing to that of an ordinary polynomial, which
must be zero. This proves the required factorization and gives $`c_\alpha`$.

The compact generator

$$
\phi_\alpha\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)
$$


is fixed by $`d\theta`$. By the
[[node:unitary_shimura.cartan_fixed_differential|fixed-subalgebra differential theorem]],
it lies in the image of the differential of $`p|_{\widetilde K}`$. Thus it
determines a
[[node:unitary_shimura.normalized_root_rotation_existence|normalized rotation]]
$`\gamma_\alpha`$ in $`\widetilde K`$. The
[[node:unitary_shimura.rank_one_coroot_comparison|diagonal comparison]]
gives $`p(\gamma_\alpha(\pi))=c_\alpha(-1)\in A`$. Since the rotation lies in
$`\widetilde K`$, its endpoint lies in $`\widetilde M`$. Making these choices
for every root gives the asserted family. $`\square`$
