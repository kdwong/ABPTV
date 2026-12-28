---
id: unitary_shimura.covered_cartan_weight_comparison
title: Cartan weight comparison in the original double cover
kind: proposition
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_cartan_pullback
  - unitary_shimura.finite_representation_cartan_weights
  - unitary_shimura.covering_subgroups
  - unitary_shimura.normalized_root_rotations
  - unitary_shimura.integrated_root_rotation_periods
verification:
  statement: accepted
  proof: accepted
---

# Cartan weight comparison in the original double cover

Let $`p:\widetilde G\to G`$ be the original central double cover, and
let $`H\le G`$. Put $`\widetilde K=p^{-1}(H)`$, with its inherited
topology and a given finite-dimensional Lie structure for which

$$
f:\widetilde K\longrightarrow G,\qquad f(k)=p(k),
$$

is smooth. Write $`d=df_1`$, $`c=d_{\mathbb C}`$. Let
$`\mathfrak b\subseteq\mathrm{Lie}(G)`$ be nilpotent, and put

$$
\mathfrak a=d^{-1}(\mathfrak b),\qquad
D_K=\lbrace X\in\mathfrak a_{\mathbb C}:cX\in D\rbrace,
$$

where $`D\subseteq\mathfrak b_{\mathbb C}`$ is a prescribed set.

For every $`j\in J`$, let
$`\varphi_j:\mathfrak{sl}_2(\mathbb R)\to\mathrm{Lie}(G)`$
be the prescribed homomorphism. Write

$$
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\qquad
Z_j^G=\varphi_j(E-F).
$$

Suppose that $`r_j:\mathrm{SL}_2(\mathbb R)\to G`$ is smooth and
has differential $`\varphi_j`$ under the standard tangent
identification. Let $`\gamma_j:\mathbb R\to\widetilde K`$ be the
prescribed [[node:unitary_shimura.normalized_root_rotations|normalized rotations]].
Thus each $`\gamma_j`$ is a smooth one-parameter subgroup, and, with
$`Z_j=\gamma_j'(0)`$, one has $`dZ_j=Z_j^G`$.

Let $`\rho`$ be a smooth finite-dimensional complex representation
of the original group $`\widetilde K`$. On
$`\mathfrak a_{\mathbb C}`$, use its
[[node:unitary_shimura.finite_representation_cartan_weights|actual differentiated action]].
Let $`\Sigma`$ be its ordinary weight set:

$$
\Sigma=\lbrace\lambda\in\mathfrak a_{\mathbb C}^*:V_\lambda\ne0\rbrace,
\qquad
V_\lambda=\lbrace v:d\rho(X)v=\lambda(X)v
\text{ for every }X\in\mathfrak a_{\mathbb C}\rbrace.
$$

**Proposition.** Suppose that for every $`j\in J`$ there are $`Y\in D`$
and $`k\in\widetilde K`$ such that

$$
Y=\pm\mathrm{Ad}_G(p(k))(iZ_j^G),
$$

and that every $`Y\in D`$ has such an expression. Then $`\Sigma`$ is
finite. For every real number $`s`$, the representation $`\rho`$ has
level at most $`s`$, relative to the original family $`(Z_j)`$, if
and only if

$$
s\ge0,\qquad |\lambda(X)|\le s
\quad\text{for every }X\in D_K,\space\lambda\in\Sigma.
$$

Moreover,

$$
\lambda(X)\in\tfrac12\mathbb Z\subseteq\mathbb C
\qquad(X\in D_K,\space\lambda\in\Sigma).
$$

**Proof.** The original map $`f`$ has
[[node:unitary_shimura.covering_subgroups|finite kernel]], so its
differential is injective. The
[[node:unitary_shimura.compact_cartan_pullback|Cartan pullback proposition]]
therefore proves nilpotence of $`\mathfrak a_{\mathbb C}`$ and both
conjugacy comparisons for $`D_K`$, using the original group
$`\widetilde K`$. It also constructs every required lift from the
ambient converse.

The [[node:unitary_shimura.finite_representation_cartan_weights|actual weight-spectrum theorem]]
now gives finiteness of $`\Sigma`$ and the stated level criterion.
The [[node:unitary_shimura.integrated_root_rotation_periods|integrated rotation period theorem]]
applied to the prescribed $`r_j`$ gives
$`\gamma_j(4\pi)=1`$. The half-integrality assertion of the same
weight-spectrum theorem then applies to every $`X\in D_K`$.
This proves all the assertions. $`\square`$

The earlier Lean edition contains the proof in [`CoveredCartanWeightComparison.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CoveredCartanWeightComparison.lean#L51).
