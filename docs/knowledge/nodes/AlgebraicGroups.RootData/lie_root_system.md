---
id: root_data.lie_root_system
title: Lie roots, coroots, and Weyl evaluation
kind: theorem
status: proved
primary_topic: AlgebraicGroups.RootData
topics:
- AlgebraicGroups.RootData
uses:
- root_data.root_systems
- root_data.weyl_groups
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Are the roots attached to the given Lie algebra and Cartan subalgebra, and
    is the splitting hypothesis retained?
  verdict: Use the canonical Mathlib construction on the given Cartan subalgebra,
    in finite dimension and characteristic zero, with nondegenerate Killing form and
    triangularizable adjoint action. No unrelated root system is supplied.
tags:
- lie-roots
- coroots
- weyl-group
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.RootData.LieRootSystem
  declarations:
  - Langlands.RootData.mem_lieRootSpace_iff
  - Langlands.RootData.lieRoot_pairing
  - Langlands.RootData.lieRoot_pairing_isInteger
  - Langlands.RootData.lieRoot_reflection_apply
  - Langlands.RootData.lieRoot_weyl_evaluation
  - Langlands.RootData.lieRoot_weyl_root_evaluation
  - Langlands.RootData.mem_lieRootSpace_weyl_iff
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equation (4.3), p. 710, and the coroot comparison (4.7), p. 711
---

# Lie roots, coroots, and Weyl evaluation

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Equation (4.3), p. 710, and the coroot comparison (4.7), p. 711. This is standard algebraic background for the Lie roots, coroots, and normalized rank-one homomorphisms used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

Let $`K`$ be a field of characteristic zero. Let $`L`$ be a finite-dimensional
Lie algebra over $`K`$ with nondegenerate Killing form, and let $`\mathfrak h`$
be a Cartan subalgebra, that is, a nilpotent Lie subalgebra equal to its
normalizer. The normalizer consists of those $`X\in L`$ for which
$`[X,\mathfrak h]\subseteq\mathfrak h`$.
Write $`\mathrm{ad}(H)(X)=[H,X]`$. Assume that, for every
$`H\in\mathfrak h`$, the sum of the generalized eigenspaces of
$`\mathrm{ad}(H)`$ over $`K`$ is all of $`L`$; this is the triangularizability
condition used here. Write $`\mathfrak h^*=\mathrm{Hom}_K(\mathfrak h,K)`$.
For a function $`\chi:\mathfrak h\to K`$, define

$$
L_\chi=\left\lbrace X\in L:\space\text{for every }H\in\mathfrak h\text{ there is }
n\in\mathbb N\text{ with }
(\mathrm{ad}(H)-\chi(H)\mathrm{id})^nX=0\right\rbrace.
$$

Here the generalized eigenspace at a scalar $`a`$ of an endomorphism $`T`$
is $`\bigcup_{n\geq0}\ker(T-a\mathrm{id})^n`$.
For every nonzero root $`\alpha\in\mathfrak h^*`$, write $`H_\alpha\in\mathfrak h`$
for its coroot. Let $`P`$ be the canonical Lie root system of $`L`$ relative
to $`\mathfrak h`$, and let $`W`$ be its Weyl group. For $`w\in W`$, denote by
$`c_w:\mathfrak h\to\mathfrak h`$ the existing contravariant coweight
isomorphism of $`P`$. Thus $`c_{uv}=c_v\circ c_u`$. The conventional left
action on $`\mathfrak h`$ is $`wH:=c_w^{-1}(H)`$; this convention introduces
no additional independently chosen action.

**Theorem.** For every function $`\chi:\mathfrak h\to K`$, its generalized
root space is characterized by

$$
X\in L_\chi
\quad\Longleftrightarrow\quad
[H,X]=\chi(H)X\quad\text{for every }H\in\mathfrak h.
$$

For every pair of roots $`\alpha,\beta`$, the root-coroot pairing satisfies

$$
\langle\beta,\alpha^\vee\rangle=\beta(H_\alpha).
$$

Moreover, $`\beta(H_\alpha)`$ is the image of an integer in $`K`$.
For every $`\lambda\in\mathfrak h^*`$ and $`H\in\mathfrak h`$, the
reflection associated to a root $`\alpha`$ acts by

$$
(s_\alpha\lambda)(H)=\lambda(H)-\lambda(H_\alpha)\alpha(H).
$$

For every $`w\in W`$, $`\lambda\in\mathfrak h^*`$, and $`H\in\mathfrak h`$,

$$
(w\lambda)(H)=\lambda(c_w(H))=\lambda(w^{-1}H).
$$

In particular, if $`w\alpha`$ denotes the actual root obtained by the
canonical permutation of the roots, then

$$
(w\alpha)(H)=\alpha(c_w(H)),
\qquad
X\in L_{w\alpha}
\quad\Longleftrightarrow\quad
[H,X]=\alpha(c_w(H))X\quad\text{for every }H\in\mathfrak h.
$$

**Proof.** Under the stated Killing-form and triangularizability hypotheses,
the generalized weight spaces of the Cartan action are genuine simultaneous
eigenspaces. Applying this equality to the adjoint action gives the first
assertion; the reverse implication also follows directly by taking the
first power in each generalized-eigenvector condition. In the canonical
root system, the root is the given linear
functional on $`\mathfrak h`$, the coroot is $`H_\alpha`$, and their pairing is
evaluation. Crystallographic integrality gives the assertion about
integers. The reflection on the dual space is
$`\lambda\mapsto\lambda-\lambda(H_\alpha)\alpha`$; evaluation at $`H`$ gives
the displayed formula. The transpose identity between the weight and
contravariant coweight maps gives
$`(w\lambda)(H)=\lambda(c_w(H))`$. Since the conventional left action on
$`\mathfrak h`$ is $`c_w^{-1}`$, this is the inverse-pullback formula.
The Weyl action sends each root functional to the functional indexed by
the canonical permutation of the roots. Substituting that functional in
the first assertion proves the final root-space characterization. $`\square`$

These assertions do not identify the Lie roots with algebraic characters
of a maximal torus without a separate comparison theorem.
