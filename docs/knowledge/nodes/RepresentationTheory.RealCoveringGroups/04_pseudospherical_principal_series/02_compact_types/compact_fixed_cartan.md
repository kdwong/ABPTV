---
id: unitary_shimura.compact_fixed_cartan
title: The fundamental Cartan in the original compact covering subgroup
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.cartan_involutions
  - unitary_shimura.cartan_decomposition
  - unitary_shimura.cartan_fixed_differential
  - unitary_shimura.covering_subgroups
  - unitary_shimura.one_parameter_subgroups
  - unitary_shimura.highest_weight_spectral_comparison
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFixedCartan
  declarations:
    - Langlands.RealCoveringGroups.isCartanSubalgebra_comap_of_fixed_range
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The fundamental Cartan in the original compact covering subgroup

Let $`\mathfrak g`$ be a finite-dimensional real semisimple Lie
algebra, let $`\vartheta`$ be a Cartan involution, and put
$`\mathfrak k=\mathfrak g^\vartheta`$. Let
$`\mathfrak b\subseteq\mathfrak g`$ be a real Cartan subalgebra whose
fixed part is self-centralizing in $`\mathfrak k`$; explicitly,

$$
\lbrace X\in\mathfrak k:[X,Y]=0\text{ for all }Y\in\mathfrak b\cap\mathfrak k\rbrace
=\mathfrak b\cap\mathfrak k.
$$

**Lemma.** If $`d:\mathfrak u\to\mathfrak g`$ is an injective real
Lie homomorphism with image $`\mathfrak k`$, then
$`\mathfrak a=d^{-1}(\mathfrak b)`$ is a Cartan subalgebra of
$`\mathfrak u`$.

**Proof.** The restriction of $`d`$ embeds $`\mathfrak a`$ in the
nilpotent Lie algebra $`\mathfrak b`$, so $`\mathfrak a`$ is
nilpotent. We prove that it is self-normalizing.

Let $`X`$ normalize $`\mathfrak a`$, and let
$`Y\in\mathfrak b\cap\mathfrak k`$. The range equality supplies
$`U\in\mathfrak a`$ with $`dU=Y`$. Hence

$$
W=[dX,Y]=d[X,U]\in\mathfrak b\cap\mathfrak k.
$$

The Cartan $`\mathfrak b`$ is abelian. Invariance of the Killing
form $`B`$ gives

$$
B(W,W)=B(dX,[Y,W])=0.
$$

The [[node:unitary_shimura.cartan_decomposition|Killing form is negative definite on the fixed algebra]],
so $`W=0`$. Thus $`dX`$ centralizes $`\mathfrak b\cap\mathfrak k`$,
and the self-centralizing hypothesis gives $`dX\in\mathfrak b`$.
Consequently $`X\in\mathfrak a`$. This proves self-normalization,
and hence the Cartan assertion. $`\square`$

**Proposition.** Let $`p:\widetilde G\to G`$ be the original central
double cover, and let $`\theta`$ be the original smooth Cartan
involution of $`G`$, with semisimple Lie algebra $`\mathfrak g`$.
Give $`\widetilde K=p^{-1}(G^\theta)`$ its inherited topology and
a finite-dimensional Lie structure for which the original projection
$`f=p|_{\widetilde K}`$ is smooth. Suppose that
$`d\theta_1=\vartheta`$, and retain the preceding hypotheses on
$`\mathfrak b`$. Then

$$
\mathfrak a=(df_1)^{-1}(\mathfrak b)
$$

is a Cartan of $`\mathrm{Lie}(\widetilde K)`$, and its actual
complexification is a Cartan of
$`\mathrm{Lie}(\widetilde K)_{\mathbb C}`$.

**Proof.** The original projection has
[[node:unitary_shimura.covering_subgroups|finite kernel]], so its
[[node:unitary_shimura.one_parameter_subgroups|differential is injective]].
The [[node:unitary_shimura.cartan_fixed_differential|actual fixed-subgroup range theorem]]
identifies its image with $`\mathfrak k`$. The lemma therefore
applies to this actual differential. The
[[node:unitary_shimura.highest_weight_spectral_comparison|Cartan complexification theorem]]
gives the final assertion. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactFixedCartan.lean#L102) includes supplementary proofs for this entry.
