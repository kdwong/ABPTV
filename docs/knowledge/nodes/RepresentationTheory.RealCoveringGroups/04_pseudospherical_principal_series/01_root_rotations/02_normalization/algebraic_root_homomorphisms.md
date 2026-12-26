---
id: unitary_shimura.algebraic_root_homomorphisms
title: Root homomorphisms and the algebraic coroot identity
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.algebraic_cartan_lie_comparison
- unitary_shimura.algebraic_coroot_differential
- unitary_shimura.ambient_cartan_root_normalization
- unitary_shimura.affine_rank_one_integration
- unitary_shimura.rank_one_coroot_comparison
- unitary_shimura.rank_one_cover_factorization
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equation (4.3) and the integration discussion, p. 710; the diagonal coroot identity preceding (4.7), p. 711
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootHomomorphisms
  declarations:
  - Langlands.RealCoveringGroups.exists_normalized_algebraicRootHom
generality:
  reviewed: true
  prompt: Does Theorem I retain the original reductive scope and construct the maps from each original algebraic root?
  verdict: The original connected split reductive group, torus, algebraic root, and algebraic coroot are retained. A1.1 supplies the actual splitting Cartan and differentiated root, and A1.2 supplies the differential of the original coroot. The normalized homomorphism is constructed. Every prescribed normalized homomorphism has a unique smooth integration, the diagonal identity for all nonzero real parameters, and a unique smooth lift from every prescribed connected source double cover.
tags:
- unitary-shimura
- abptv
---

# Root homomorphisms and the algebraic coroot identity

This is Theorem I of the root-rotation development. It replaces assertions 1 and 2 of the former combined theorem.

Let $`\mathbf G`$ be a connected split reductive algebraic group over $`\mathbb R`$, and give $`G=\mathbf G(\mathbb R)`$ its usual compatible finite-dimensional real Lie group structure. Let $`\theta`$ be a Cartan involution. Let $`\mathbf B`$ be a real Borel subgroup and $`\mathbf A`$ a split maximal torus with

$$
A=B\cap\theta(B),\qquad A=\mathbf A(\mathbb R),\quad B=\mathbf B(\mathbb R).
$$

Write $`\iota:A\hookrightarrow G`$ for the inclusion, $`\mathfrak g=\mathrm{Lie}(G)`$, and $`\mathfrak a=\mathrm{Lie}(A)`$, identified with its image under $`d\iota_1`$.

Put

$$
S=\mathrm{SL}_2(\mathbb R),\qquad
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
\tau(X)=-X^{\mathsf T}.
$$

For an algebraic root $`\alpha`$ of $`(\mathbf G,\mathbf A)`$, let $`\alpha_{\mathbb R}:A\to\mathbb R^\times`$ be its real-point character. Set

$$
\mathfrak g_\alpha
=\lbrace X\in\mathfrak g:[h,X]=d(\alpha_{\mathbb R})_1(h)X
       \text{ for every }h\in\mathfrak a\rbrace.
$$

Let $`\alpha^\vee:\mathbb G_{m,\mathbb R}\to\mathbf A`$ be its original algebraic coroot, with real-point map $`\alpha^\vee_{\mathbb R}:\mathbb R^\times\to A`$. Identify $`T_1\mathbb R^\times`$ with $`\mathbb R`$.

**Theorem I.** For every algebraic root $`\alpha`$ there exists a nonzero real Lie algebra homomorphism $`\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$ satisfying

$$
\varphi_\alpha(H)=d(\iota\circ\alpha^\vee_{\mathbb R})_1(1),\qquad
\varphi_\alpha(E)\in\mathfrak g_\alpha,\qquad
\varphi_\alpha\circ\tau=d\theta_1\circ\varphi_\alpha.
$$

For every such $`\varphi_\alpha`$, there is a unique smooth homomorphism $`\Phi_\alpha:S\to G`$ with differential $`\varphi_\alpha`$, under the usual matrix identification of $`\mathrm{Lie}(S)`$. For every $`t\in\mathbb R^\times`$,

$$
\Phi_\alpha\begin{pmatrix}t&0\\0&t^{-1}\end{pmatrix}
=\iota(\alpha^\vee_{\mathbb R}(t)).
$$

If $`p:\widetilde G\to G`$ is any smooth central double cover and $`q:\widetilde S\to S`$ is the connected smooth double cover, there is a unique smooth homomorphism

$$
\widetilde\Phi_\alpha:\widetilde S\to\widetilde G,
\qquad p\circ\widetilde\Phi_\alpha=\Phi_\alpha\circ q.
$$

## Proof

**Proof.** Comparison A1.1 identifies the original algebraic root with its differentiated root in the actual splitting Cartan and supplies the required reductive and Cartan-form properties. The proved ambient-Cartan normalization theorem therefore constructs a nonzero Lie homomorphism with the stated root-space and involution conditions, carrying $`H`$ to the canonical Lie coroot. Comparison A1.2 identifies that Lie coroot with $`d(\iota\circ\alpha^\vee_{\mathbb R})_1(1)`$.

For each normalized homomorphism satisfying the displayed conditions, apply the affine real-point integration theorem. It gives the unique smooth map $`\Phi_\alpha`$ with the prescribed differential. The all-parameter diagonal-comparison theorem, applied to the original algebraic coroot followed by its inclusion into $`\mathbf G`$, gives the diagonal identity for every nonzero real $`t`$. Finally, the smooth covering-lift theorem gives the unique homomorphism $`\widetilde\Phi_\alpha`$. This completes the proof. $`\square`$

## Formal proof status

The declaration `exists_normalized_algebraicRootHom` constructs the normalized Lie homomorphism from the original geometric hypotheses and identifies its diagonal value with the differential of the original algebraic coroot. The earlier [integration theorem](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AlgebraicRootHomomorphisms.lean#L272) proves unique smooth integration for every prescribed normalized homomorphism, the diagonal identity for every nonzero real parameter, and the unique smooth lift from any prescribed connected smooth source double cover.

The prerequisites are A1.1, A1.2, ambient Cartan normalization, affine real-point integration, the all-parameter coroot comparison, and smooth covering lift. The compact subgroup comparison A1.3 and Theorem II are not prerequisites of Theorem I.

Theorem I constructs homomorphisms and proves their diagonal restriction. The smooth compact curve, its endpoint membership, and sign uniqueness are the subject of Theorem II; periods and spectra are separate consequences.
