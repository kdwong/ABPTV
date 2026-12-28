---
id: root_data.type_c_short_root_transport
title: Short-root transport and parity in type C
kind: proposition
status: proved
primary_topic: AlgebraicGroups.RootData
topics:
- AlgebraicGroups.RootData
uses:
- root_data.coordinate_root_datum_base_change
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.RootData.TypeCShortRootTransport
  declarations:
  - Langlands.RootData.typeCPair
  - Langlands.RootData.typeCReflection
  - Langlands.RootData.typeC_pairing_mod_two
  - Langlands.RootData.typeC_pairing_mod_two_add
  - Langlands.RootData.typeC_star_pairing_mod_two
  - Langlands.RootData.typeC_long_pairing_mod_two
  - Langlands.RootData.typeC_reflect_long_on_difference
  - Langlands.RootData.typeC_reflect_between_star_roots
  - Langlands.RootData.typeC_shortRoot_value_eq_difference
  - Langlands.RootData.typeC_shortRoot_iff_not_maximal_length
  - Langlands.RootData.exists_typeC_indexing_of_hasCartanType
verification:
  alignment: pending
---

# Short-root transport and parity in type C

**Proposition.** Let $`r\geq2`$ and realize $`C_r`$ in its standard
orthogonal coordinates $`e_0,\dots,e_{r-1}`$. For distinct $`i,j`$, the
short roots supported on $`\lbrace i,j\rbrace`$ form one orbit under the long-root
reflections. If $`0<i<j`$, then

$$
s_{e_0-e_i}(e_0-e_j)=e_i-e_j,\qquad
\langle e_0-e_i,(e_0-e_j)^\vee\rangle=1.
$$

For every coroot $`v`$, the pairing with a long root is even, and

$$
\langle e_i-e_j,v\rangle\equiv
\langle e_0-e_i,v\rangle+\langle e_0-e_j,v\rangle\pmod 2.
$$

In particular, the pairing matrix of the roots $`e_0-e_i`$ for $`i>0`$
with their coroots has zero diagonal and every off-diagonal entry is
one modulo two.

**Proof.** Reflection in $`2e_i`$ changes the sign of the $`i`$-th
coordinate. The long-root reflections therefore act transitively on
the four sign choices for the fixed support of a short root. The
coroots of $`e_0-e_i`$ and $`2e_i`$ are $`e_0-e_i`$ and $`e_i`$, respectively.
The reflection formula gives the displayed identity. The parity
claims follow by evaluating the indicated coordinate pairings.
$`\square`$

Any based root system of Cartan type $`C_r`$ admits this indexing with
the same Cartan integers and Weyl reflections, by the
[[node:root_data.coordinate_root_datum_base_change|equivalence with the integral coordinate datum]].
