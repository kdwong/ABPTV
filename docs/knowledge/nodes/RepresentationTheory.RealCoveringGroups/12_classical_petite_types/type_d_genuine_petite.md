---
id: unitary_shimura.type_d_genuine_petite
title: Genuine petite compact types of the split even spin double cover
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_genuine_petite_compact_types
- unitary_shimura.genuine_petite_compact_parametrization
- unitary_shimura.type_d_middle_exterior_tensor
- unitary_shimura.compact_multiplicity_weyl_action
- unitary_shimura.orthogonal_hodge_operator
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 12.8 and Table 5, p. 734
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalGenuinePetite
  declarations:
  - Langlands.RealCoveringGroups.exists_original_typeD_genuine_petite_compact_classification
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Genuine petite compact types of the split even spin double cover

For $`n\geq 3`$, the genuine petite compact types of the connected double
cover of $`\mathrm{Spin}(n,n)`$ are the four families in [[result:12.8]].
Their inducing classes and contravariant Weyl multiplicities are those
specified in Table 5, with the normalized complement label
$`\epsilon\sigma`$ in even middle degree.

**Proof.** The compact comparison identifies the covering compact subgroup
with the product of the two definite spin groups and identifies its Weyl
quotient by the prescribed quarter turns. The special linear
classification gives the single-factor rows. Clifford multiplication
gives the exterior rows, with complementation corresponding to the
Hodge operator in middle degree. Exchanging the compact factors
preserves the Weyl action. The contravariant multiplicity follows from
self-duality of the listed Weyl representations. The petite
parametrization and the type $`D`$ Weyl classification give exhaustion.
The proof in [[result:12.8]] specifies the highest weights and signs.
$`\square`$
