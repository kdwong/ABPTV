---
id: unitary_shimura.ambient_cartan_root_normalization
title: Normalized root homomorphisms from the original Cartan subalgebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- root_data.derived_cartan
- unitary_shimura.semisimple_root_normalization
generality:
  reviewed: true
  prompt: Does normalization use the original ambient Cartan and its roots, without a separately
    supplied derived Cartan or a preconstructed homomorphism?
  verdict: The derived Cartan is its actual intersection with the derived ideal. The restricted nonzero
    root and the Lie homomorphism are conclusions. The central radical and the Cartan-involution
    hypotheses remain explicit.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equation (4.3) and its following normalization and sign discussion, p. 710
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientRootNormalization
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.DerivedCartanRootComparison
  declarations:
  - Langlands.RealCoveringGroups.isCartanSubalgebra_comap_derivedSeries
  - Langlands.RealCoveringGroups.fixedLieSubalgebra_le_derivedSeries_of_neg_cartan
  - Langlands.RealCoveringGroups.root_apply_center_eq_zero
  - Langlands.RealCoveringGroups.exists_root_comap_derivedSeries
  - Langlands.RealCoveringGroups.exists_rootEquiv_derivedCartan
  - Langlands.RealCoveringGroups.exists_rootSpanEquiv_dual_derivedCartan
  - Langlands.RealCoveringGroups.exists_rootSystem_on_ambientRootSpan
  - Langlands.RealCoveringGroups.ambientRootHom_H_eq_derived_coroot
  - Langlands.RealCoveringGroups.exists_ambient_cartan_root_sl2Hom
  - Langlands.RealCoveringGroups.ambient_cartan_root_generator_eq_or_eq_neg
---

# Normalized root homomorphisms from the original Cartan subalgebra

**Source in ABPTV.** This is the reductive Lie-algebra step in the normalization following ABPTV (4.3), p. 710. It is not a separately numbered theorem of the paper. The comparison with roots of the original algebraic torus is a further assertion.

Let $`\mathfrak g`$ be a finite-dimensional real Lie algebra whose solvable radical equals its center. Put $`\mathfrak d=[\mathfrak g,\mathfrak g]`$. Let $`\mathfrak a`$ be a splitting Cartan subalgebra: it is nilpotent, equal to its normalizer, and its adjoint action is triangularizable over $`\mathbb R`$. Put

$$
\mathfrak a_{\mathrm{der}}=\mathfrak a\cap\mathfrak d.
$$

This is the original intersection, regarded as a subalgebra of $`\mathfrak d`$. Its Cartan and triangularizability properties follow from [[node:root_data.derived_cartan|the Cartan-intersection theorem]].

For a root $`\alpha`$ of $`\mathfrak a`$, write $`\alpha_{\mathrm{der}}`$ for its restriction to $`\mathfrak a_{\mathrm{der}}`$. Its generalized root space is

$$
\mathfrak g_\alpha=\lbrace X\in\mathfrak g:\space\text{for every }h\in\mathfrak a\text{ there exists }n\geq0\text{ such that }(\mathrm{ad}(h)-\alpha(h)\mathrm{id})^nX=0\rbrace.
$$

Let $`\vartheta`$ be a Lie algebra automorphism of $`\mathfrak g`$ acting as $`-1`$ on $`\mathfrak a`$. Assume that its restriction to $`\mathfrak d`$ is an involution and that

$$
(X,Y)\longmapsto-\kappa_{\mathfrak d}(X,\vartheta Y)
$$

is positive definite, where $`\kappa_{\mathfrak d}`$ denotes the Killing form of $`\mathfrak d`$. Put

$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix},\qquad J=E-F,
$$

and write $`\tau(X)=-X^{\mathsf T}`$.

**Theorem.** For every nonzero root $`\alpha`$ of $`\mathfrak a`$, its restriction $`\alpha_{\mathrm{der}}`$ is a nonzero root of $`\mathfrak a_{\mathrm{der}}`$ in $`\mathfrak d`$. There exists a nonzero Lie algebra homomorphism

$$
\varphi:\mathfrak{sl}_2(\mathbb R)\longrightarrow\mathfrak g
$$

such that

$$
\varphi(H)=H_{\alpha_{\mathrm{der}}},\qquad
\varphi(E)\in\mathfrak g_\alpha,\qquad
\varphi(\tau X)=\vartheta(\varphi(X))\quad
\text{for every }X\in\mathfrak{sl}_2(\mathbb R).
$$

Here $`H_{\alpha_{\mathrm{der}}}`$ is the canonical Lie coroot in the actual derived Cartan, included into $`\mathfrak g`$. In fact $`\varphi(E)`$ satisfies the ordinary eigenspace equations for $`\alpha`$. If $`\varphi`$ and $`\psi`$ are two such nonzero homomorphisms for the same root, then

$$
\psi(J)=\varphi(J)\quad\text{or}\quad\psi(J)=-\varphi(J).
$$

**Proof.** Every root vanishes on the center, since the adjoint action of a central element is zero. The center--derived decomposition gives

$$
\mathfrak a=Z(\mathfrak g)\oplus\mathfrak a_{\mathrm{der}}.
$$

Since $`\alpha`$ is nonzero, its restriction to $`\mathfrak a_{\mathrm{der}}`$ is nonzero. Every nonzero generalized root space lies in $`\mathfrak d`$; restriction of its adjoint equations therefore gives a nonzero generalized root space for $`\alpha_{\mathrm{der}}`$ in $`\mathfrak d`$.

Apply [[node:unitary_shimura.semisimple_root_normalization|semisimple root normalization]] in $`\mathfrak d`$ for the constructed splitting Cartan and restricted root. Include the resulting homomorphism into the original $`\mathfrak g`$. The central summand acts trivially and $`\alpha`$ vanishes on that summand, so the eigenspace equations on $`\mathfrak a_{\mathrm{der}}`$ are exactly the original equations on $`\mathfrak a`$. The coroot and involution identities are preserved by the original ideal inclusion.

Every homomorphism from $`\mathfrak{sl}_2(\mathbb R)`$ has image in $`\mathfrak d`$, since $`\mathfrak{sl}_2(\mathbb R)`$ is perfect. Thus two normalized homomorphisms for the original root restrict to homomorphisms for the same root in $`\mathfrak d`$. The semisimple sign-uniqueness theorem applies, and inclusion into $`\mathfrak g`$ preserves the resulting equality. $`\square`$

This theorem does not deduce central radical, splitting of the original Cartan, or the algebraic coroot identity from the original algebraic group. Those remain assertions of the full root-rotation theorem.

**Corollary.** Restriction gives a bijection from the roots of $`\mathfrak a`$ to the roots of $`\mathfrak a_{\mathrm{der}}`$ in $`\mathfrak d`$. It identifies the real span of the roots of $`\mathfrak a`$ with $`\mathfrak a_{\mathrm{der}}^*`$. The canonical root pairing of $`\mathfrak d`$ induces a reduced crystallographic root system on that span, with each coroot acting by evaluation at the canonical coroot vector in $`\mathfrak a_{\mathrm{der}}`$.

**Proof.** Every ambient root vanishes on $`Z(\mathfrak g)`$, so two ambient roots with the same restriction coincide. Conversely, let $`\beta`$ be a root of $`\mathfrak a_{\mathrm{der}}`$ and choose a nonzero vector $`X`$ in its root space in $`\mathfrak d`$. Extend $`\beta`$ by zero on $`Z(\mathfrak g)`$. Since $`[z,X]=0`$ for every $`z\in Z(\mathfrak g)`$, the extension has $`X`$ as a root vector in $`\mathfrak g`$, so it is an ambient root.

The root span vanishes on the center, so restriction is injective on that span. The roots of the derived Cartan span $`\mathfrak a_{\mathrm{der}}^*`$ by the semisimple root system theorem, so restriction is surjective. Pull back the canonical pairing by the restriction isomorphism on the first factor and use the identity on the second factor $`\mathfrak a_{\mathrm{der}}`$. This gives the stated root system and coroot evaluations. $`\square`$

**Corollary.** If $`\vartheta`$ negates $`\mathfrak a`$, then
$`\mathfrak g^\vartheta\subseteq\mathfrak d`$.

**Proof.** The center is contained in $`\mathfrak a`$, so $`\vartheta`$
negates the center. Both the center and the derived ideal are invariant
under automorphisms. In the direct sum of these two ideals, the central
component of a fixed vector is therefore equal to its negative and
hence zero. $`\square`$
