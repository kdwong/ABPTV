---
id: unitary_shimura.original_pseudospherical_central_character_bijection_by_type
title: Central restriction in the corrected range of split Dynkin types
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- root_data.classified_root_lengths
- unitary_shimura.pseudospherical_global_center_all_metaplectic
- unitary_shimura.f4_pseudospherical_center_complement
- unitary_shimura.odd_type_c_pseudospherical_center_complement
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalCentralCharacters
  declarations:
  - Langlands.RealCoveringGroups.exists_original_pseudospherical_global_central_character_bijection_of_classified_type
  - Langlands.RealCoveringGroups.exists_original_pseudospherical_global_central_character_bijection_of_classified_type_on_antiFixed
verification:
  alignment: pending
---

# Central restriction in the corrected range of split Dynkin types

**Proposition.** Let $\mathbf G$ be split, algebraically simply connected,
and geometrically almost simple over $\mathbb R$. Let $\mathbf B$ be a
geometric Borel subgroup defined over $\mathbb R$, let $\theta$ be a
Cartan involution associated to a compact real form, and put
$M=\mathbf B(\mathbb R)\cap\mathbf G(\mathbb R)^\theta$. Let
$p:\widetilde G\to\mathbf G(\mathbb R)$ be a connected nontrivial
double cover and put $\widetilde M=p^{-1}(M)$. Suppose that the splitting
Cartans negated by the original involution have a common valid Dynkin
type other than $B_r$ or $C_{2n}$.
Then restriction gives a bijection between the genuine pseudospherical
classes of $\widetilde M$ and the genuine characters of
$Z(\widetilde G)$. The character assigned to a class gives the scalar
action of $Z(\widetilde G)$ on every representative.

**Proof.** The split Cartan in each case is negated by the differential
of the original involution. In simply laced type the
[[node:root_data.classified_root_lengths|root lengths are equal]].
In this case and in type $G_2$,
[[node:unitary_shimura.pseudospherical_global_center_all_metaplectic|the rank-one maps are metaplectic]],
and central restriction is bijective. The remaining Dynkin types are
$F_4$ and $C_r$ with $r$ odd. Apply the
[[node:unitary_shimura.f4_pseudospherical_center_complement|type $F_4$ complement]]
or the
[[node:unitary_shimura.odd_type_c_pseudospherical_center_complement|odd symplectic complement]],
respectively. In each case the equivalence is given by restriction of
the character of the covering Cartan center. $\square$
