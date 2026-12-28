---
id: unitary_shimura.cartan_fixed_differential
title: Lie algebra of the Cartan fixed subgroup and its covering preimage
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.cartan_decomposition
- unitary_shimura.lie_group_differential
- unitary_shimura.one_parameter_subgroups
- unitary_shimura.rank_one_cover_factorization
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 4.1, pp. 709-710, and the Cartan-compatible normalization following (4.3), p. 710
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Is the compact subgroup the original fixed subgroup or its original covering preimage, and is differential range equality a conclusion?
  verdict: The inherited subgroup topologies and supplied finite-dimensional boundaryless Lie structures are retained. The covering preimage theorem assumes only the original covering map and smooth composite projection; no ambient covering-group atlas, compactness theorem, Cartan positivity, or differential-range equality is assumed.
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
  declarations:
  - Langlands.RealCoveringGroups.smooth_oneParameter_fixed_of_mfderiv_fixed
  - Langlands.RealCoveringGroups.range_mfderiv_preimage_cartanFixedSubgroup
  - Langlands.RealCoveringGroups.range_mfderiv_cartanFixedSubgroup
---

# Lie algebra of the Cartan fixed subgroup and its covering preimage

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709-710, and the normalization following (4.3), p. 710. This is the fixed-subgroup Lie-algebra theorem used in the compact normalization. It is auxiliary Lie theory, not a separately numbered theorem of ABPTV.

**Definitions.** Let $`G`$ be a finite-dimensional Hausdorff real Lie group without boundary, and let $`\theta:G\to G`$ be an automorphism such that both $`\theta`$ and $`\theta^{-1}`$ are smooth. Put

$$
K=G^\theta=\lbrace g\in G:\theta(g)=g\rbrace,\qquad
\mathfrak g^\theta=\lbrace X\in\mathrm{Lie}(G):d\theta_1(X)=X\rbrace.
$$

A smooth one-parameter subgroup is a smooth map $`\gamma:\mathbb R\to G`$ satisfying $`\gamma(0)=1`$ and $`\gamma(s+t)=\gamma(s)\gamma(t)`$ for all real $`s,t`$; its tangent generator is $`d\gamma_0(1)`$.

**Lemma.** A smooth one-parameter subgroup whose tangent generator belongs to $`\mathfrak g^\theta`$ takes its values in $`K`$.

**Proof.** The maps $`\theta\circ\gamma`$ and $`\gamma`$ are smooth one-parameter subgroups. The chain rule and the fixed-generator hypothesis give the same tangent generator for both maps. Uniqueness of a smooth one-parameter subgroup with a prescribed tangent generator implies $`\theta\circ\gamma=\gamma`$. $`\square`$

**Theorem.** Suppose $`K`$, with its inherited topology, is supplied with a finite-dimensional real Lie-group structure without boundary such that its original inclusion $`j:K\hookrightarrow G`$ is smooth. Then

$$
\mathrm{range}(dj_1)=\mathfrak g^\theta.
$$

**Proof.** Differentiating $`\theta\circ j=j`$ gives one inclusion. Conversely, let $`X\in\mathfrak g^\theta`$. Construct the smooth one-parameter subgroup $`\gamma`$ with generator $`X`$. By the lemma, $`\gamma`$ takes values in $`K`$ and therefore defines a continuous curve $`\kappa:\mathbb R\to K`$. The differential of the smooth injective homomorphism $`j`$ is injective. Smooth cancellation for an injective differential, applied at zero to $`j\circ\kappa=\gamma`$, proves that $`\kappa`$ is smooth at zero for the supplied Lie structure on $`K`$. The chain rule gives $`dj_1(d\kappa_0(1))=X`$. $`\square`$

**Theorem.** Let $`p:\widetilde G\to G`$ be a central double cover, where $`\widetilde G`$ has a Hausdorff topology for which $`p`$ is a covering map. Put

$$
\widetilde K=p^{-1}(K).
$$

Suppose $`\widetilde K`$, with its inherited topology, is supplied with a finite-dimensional real Lie-group structure without boundary such that the original composite

$$
i:\widetilde K\hookrightarrow\widetilde G\xrightarrow{p}G
$$

is smooth. Then

$$
\mathrm{range}(di_1)=\mathfrak g^\theta.
$$

**Proof.** The identity $`\theta\circ i=i`$ gives one inclusion after differentiation. Conversely, let $`X\in\mathfrak g^\theta`$, and construct the smooth one-parameter subgroup $`\gamma`$ of $`G`$ with generator $`X`$. By the lemma, $`\gamma`$ takes values in $`K`$. Since $`\mathbb R`$ is simply connected, $`\gamma`$ has a continuous lift $`\eta:\mathbb R\to\widetilde G`$ with $`\eta(0)=1`$. Its values lie in $`\widetilde K`$, since $`p\circ\eta=\gamma`$. Regard this lift as a continuous curve $`\widetilde\kappa`$ in $`\widetilde K`$. The homomorphism $`i`$ has finite kernel, hence its differential is injective. Smooth cancellation applied to $`i\circ\widetilde\kappa=\gamma`$ proves that $`\widetilde\kappa`$ is smooth at zero. The chain rule yields

$$
di_1\bigl(d\widetilde\kappa_0(1)\bigr)=d\gamma_0(1)=X.
$$

This completes the proof. $`\square`$

Neither theorem asserts existence of the supplied Lie structures on the subgroups or compactness of those subgroups. Involutivity and Cartan positivity are unnecessary for these differential identities. The covering theorem uses the original central cover and inverse-image subgroup. It requires no Lie-group structure on the ambient covering group. Equality of differential ranges is a conclusion.
