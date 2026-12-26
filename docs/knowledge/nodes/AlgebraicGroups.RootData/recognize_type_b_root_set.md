---
id: root_data.recognize_type_b_root_set
title: Recognition of type B from the coordinate root set
kind: theorem
status: proved
primary_topic: AlgebraicGroups.RootData
topics:
- AlgebraicGroups.RootData
uses:
- root_data.standard_coordinate_root_sets
- root_data.classical_root_datum_coordinates
- root_data.coordinate_root_datum_base_change
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.RootData.RecognizeTypeBRootSet
  declarations:
  - Langlands.RootData.exists_hasCartanType_B_of_rootSetB
  - Langlands.RootData.exists_based_hasCartanType_B_of_rootSetB
verification:
  alignment: pending
---

# Recognition of type B from the coordinate root set

**Proposition.** Let $`P`$ be a finite real crystallographic root system
whose root set in a basis $`(e_i)_{i=1}^r`$ is
$`\lbrace\pm e_i\rbrace\cup\lbrace\pm e_i\pm e_j\mid i\ne j\rbrace`$. If $`r\geq1`$, then
$`P`$ admits an ordered base with the standard Cartan matrix of type $`B_r`$.
Its simple roots are $`e_i-e_{i+1}`$ for $`1\le i<r`$ and $`e_r`$ at the
last index.

**Proof.** The linear map carrying the given basis to the classical
coordinate basis of the standard type $`B_r`$ root datum carries the root
set onto the standard one. A linear equivalence preserving the root set
of a finite real root system also preserves the corresponding coroots.
Transporting the standard base and its ordering preserves the Cartan
matrix and gives the stated coordinate formulas.
$`\square`$
