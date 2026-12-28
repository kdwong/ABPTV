---
id: harish_chandra.dual_admissible
title: Admissibility of the finite contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_transpose
- harish_chandra.finite_multiplicity
- harish_chandra.dual_separation
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualAdmissible
  declarations:
  - Langlands.HarishChandra.finite_opposite_intertwining
  - Langlands.HarishChandra.dual_admissible
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Admissibility of the finite contragredient

**Lemma.** Let $`K`$ be reductive, $`V`$ an admissible rational $`K`$-module and $`U`$ a finite-dimensional rational $`K`$-module. Then $`\mathrm{Hom}_K(V,U)`$ is finite-dimensional. The finite contragredient of $`V`$ is admissible.

**Proof.** The space $`D=\mathrm{Hom}_K(U,V)`$ is finite-dimensional. The map

$$
\mathrm{Hom}_K(V,U)\longrightarrow
\mathrm{Hom}_{\mathbb C}(D,\mathrm{End}_{\mathbb C}U),\qquad
b\longmapsto(a\longmapsto ba)
$$

is injective. Indeed, by complete reducibility there is a retraction $`r:U\to b(V)`$ and a section $`s:b(V)\to V`$ of $`b`$. Thus $`b s r`$ is the identity on the image of $`b`$, and the vanishing of every $`ba`$ forces $`b=0`$. Transposing the pairing $`U\times V\to\mathbb C`$ associated with a map $`U\to V^\vee`$ embeds $`\mathrm{Hom}_K(U,V^\vee)`$ in $`\mathrm{Hom}_K(V,U^*)`$. The full dual of $`U`$ is finite-dimensional and rational, proving the assertion. $`\square`$
