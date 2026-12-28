---
id: unitary_shimura.compact_root_rotation_construction
title: Compact root rotations and sign uniqueness
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.algebraic_cartan_lie_comparison
- unitary_shimura.cartan_fixed_lie_structure
- unitary_shimura.ambient_cartan_root_normalization
- unitary_shimura.cartan_fixed_differential
- unitary_shimura.normalized_root_rotation_existence
- unitary_shimura.normalized_root_rotation_sign
- unitary_shimura.rank_one_coroot_comparison
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.lie_group_exponential
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Normalization and sign discussion following (4.3), p. 710; equation (4.6) and the coroot endpoint identity (4.7), p. 711
verification:
  statement: accepted
  proof: accepted
generality:
  reviewed: true
  prompt: Does Theorem II construct the curve and endpoint in the original subgroups without assuming their existence or membership?
  verdict: The original hypotheses and conclusions are unchanged. Comparisons A1.1 and A1.3 supply the original Cartan and root identifications and compact subgroup Lie structures. The assumed diagonal differential identity gives the original coroot endpoint directly. The complete formal proof establishes the compact curve, tangent and exponential identities, endpoint membership, and simultaneous sign alternatives for the given normalized maps. Theorem I is not a dependency of this statement.
tags:
- unitary-shimura
- abptv
---

# Compact root rotations and sign uniqueness

This is Theorem II of the root-rotation development. It replaces assertions 3 and 4 of the former combined theorem.

Let $`\mathbf G`$ be a connected split reductive real algebraic group and let $`G=\mathbf G(\mathbb R)`$ have its usual compatible finite-dimensional Lie structure. Let $`\theta`$ be a Cartan involution. Let $`\mathbf B`$ be a real Borel subgroup and $`\mathbf A`$ a split maximal torus such that $`A=B\cap\theta(B)`$, where $`A=\mathbf A(\mathbb R)`$ and $`B=\mathbf B(\mathbb R)`$. Write $`\iota:A\hookrightarrow G`$ for the inclusion. Let

$$
p:\widetilde G\to G,\qquad \ker p=\lbrace1,\epsilon\rbrace,\quad\epsilon\ne1,
$$

be a smooth central double cover. Define, with their original group operations and inherited topologies,

$$
K=G^\theta,\qquad M=A\cap K,\qquad
\widetilde K=p^{-1}(K),\qquad \widetilde M=p^{-1}(M).
$$

Put $`S=\mathrm{SL}_2(\mathbb R)`$ and let $`q:\widetilde S\to S`$ be its connected smooth double cover. In $`\mathfrak{sl}_2(\mathbb R)`$ put

$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad \tau(X)=-X^{\mathsf T}.
$$

Fix an algebraic root $`\alpha`$ of $`(\mathbf G,\mathbf A)`$. Write $`\alpha_{\mathbb R}`$ and $`\alpha^\vee_{\mathbb R}`$ for its real-point character and original algebraic coroot map. In $`\mathfrak g=\mathrm{Lie}(G)`$, identify $`\mathfrak a=\mathrm{Lie}(A)`$ by the actual inclusion, and put

$$
\mathfrak g_\alpha=\lbrace X\in\mathfrak g:[h,X]=d(\alpha_{\mathbb R})_1(h)X
          \text{ for all }h\in\mathfrak a\rbrace.
$$

Let $`\varphi:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$ be a nonzero real Lie algebra homomorphism satisfying

$$
\varphi(H)=d(\iota\circ\alpha^\vee_{\mathbb R})_1(1),\qquad
\varphi(E)\in\mathfrak g_\alpha,\qquad
\varphi\circ\tau=d\theta_1\circ\varphi.
$$

Let $`\Phi:S\to G`$ and $`\widetilde\Phi:\widetilde S\to\widetilde G`$ be smooth homomorphisms satisfying $`d\Phi_1=\varphi`$ and $`p\circ\widetilde\Phi=\Phi\circ q`$. Theorem I supplies these maps.

**Theorem II.** The original $`K`$ and $`\widetilde K`$ have their canonical compact embedded Lie subgroup structures. Set $`Z=\varphi(J)`$, and let $`\widetilde Z=(dp_1)^{-1}(Z)`$ in $`\mathrm{Lie}(\widetilde G)`$. Then $`Z\in\mathrm{Lie}(K)`$ and $`\widetilde Z\in\mathrm{Lie}(\widetilde K)`$ under the original inclusions. There is a unique smooth one-parameter subgroup $`\gamma:\mathbb R\to\widetilde K`$ with projected tangent generator $`Z`$.

Let

$$
r(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix},
$$

and let $`\widetilde r:\mathbb R\to\widetilde S`$ be its lift with $`\widetilde r(0)=1`$. For every real $`t`$, as equalities in the original ambient groups,

$$
\gamma(t)=\exp_{\widetilde G}(t\widetilde Z)
=\widetilde\Phi(\widetilde r(t)),\qquad
p(\gamma(t))=\Phi(r(t)).
$$

The prescribed endpoint $`\widetilde m=\gamma(\pi)`$ satisfies

$$
\widetilde m\in\widetilde M,\qquad
p(\widetilde m)=\Phi(-I)=\iota(\alpha^\vee_{\mathbb R}(-1))\in M.
$$

For any other nonzero Lie homomorphism $`\psi`$ satisfying the same three normalization conditions for $`\alpha`$, let $`\delta`$ be its resulting compact rotation. Then either

$$
\psi(J)=\varphi(J),\quad \delta(t)=\gamma(t)\quad(t\in\mathbb R),
$$

or

$$
\psi(J)=-\varphi(J),\quad \delta(t)=\gamma(-t)\quad(t\in\mathbb R).
$$

Consequently $`\delta(\pi)=\gamma(\pi)`$ or $`\delta(\pi)=\gamma(\pi)^{-1}`$.

## Proof

**Proof.** By Comparison A1.3, the original compact groups have the required Lie structures, smooth inclusions, and restricted covering. Since $`\tau(J)=J`$, normalization gives $`d\theta_1(Z)=Z`$. The fixed-subgroup differential theorem therefore places $`Z`$ in the image of the differential of $`\widetilde K\to G`$. The normalized one-parameter existence theorem constructs the unique smooth curve $`\gamma`$ with this projected tangent generator.

The comparison of normalized rotations with lifted matrix rotations identifies the ambient image of $`\gamma(t)`$ with $`\widetilde\Phi(\widetilde r(t))`$. Naturality of the Lie group exponential gives the displayed exponential identity. The assumed equality $`\varphi(H)=d(\iota\circ\alpha^\vee_{\mathbb R})_1(1)`$ and the cocharacter comparison theorem give $`\Phi(-I)=\iota(\alpha^\vee_{\mathbb R}(-1))`$. This element lies in $`A`$ by the original coroot factorization and lies in $`K`$ by the compact-rotation construction. It belongs to $`M`$, and its prescribed lift $`\gamma(\pi)`$ belongs to $`\widetilde M`$.

Comparison A1.1 permits the ambient-Cartan sign theorem to be applied to $`\varphi`$ and $`\psi`$ for the original algebraic root. Their compact generators are equal or opposite. The injectivity of the covering differential gives the same alternative for their lifts. One-parameter uniqueness gives equality or reversal of the curves. Finally, $`\gamma(-\pi)=\gamma(\pi)^{-1}`$ by the subgroup law. This completes the proof. $`\square`$

## Formal proof status

The complete formal proof is `Langlands.RealCoveringGroups.compact_root_rotation_construction` in `CompactRootRotationConstruction.lean`. The auxiliary theorem `algebraic_root_generator_eq_or_eq_neg` proves the sign comparison for the original algebraic root. Both declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

[[node:unitary_shimura.algebraic_cartan_lie_comparison|Comparison A1.1]] and [[node:unitary_shimura.cartan_fixed_lie_structure|Comparison A1.3]] supply the original Cartan and roots and the compact subgroup Lie structures. The fixed-subgroup differential theorem, normalized one-parameter existence and uniqueness, exponential naturality, and the cocharacter comparison complete the proof. The rotation-comparison lemmas accompanying [[node:unitary_shimura.integrated_root_rotation_periods|III]] identify the prescribed lift; their use imposes no period hypothesis.

Theorem I is needed when constructing the normalized maps for every original algebraic root. Those maps and the original coroot differential identity are already hypotheses of Theorem II, so Theorem I is not a logical dependency of the present result.

No period, endpoint square, or spectral condition is assumed or asserted in Theorem II. These are the separate period result III and spectral corollary IV.

The earlier Lean edition contains the proof in [`CompactRootRotationConstruction.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactRootRotationConstruction.lean).
