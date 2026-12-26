---
id: root_data.recognize_type_c_root_set
title: Recognition of type C from the coordinate root set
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
  - LanglandsLean.AlgebraicGroups.RootData.RecognizeTypeCRootSet
  declarations:
  - Langlands.RootData.exists_hasCartanType_C_of_rootSetC
  - Langlands.RootData.exists_based_hasCartanType_C_of_rootSetC
verification:
  alignment: pending
---

# Recognition of type C from the coordinate root set

**Proposition.** Let $`P`$ be a finite real crystallographic root system
whose root set in a basis $`(e_i)_{i=1}^r`$ is
$`\lbrace\pm 2e_i\rbrace\cup\lbrace\pm e_i\pm e_j\mid i\ne j\rbrace`$.
Then the ordered roots $`e_1-e_2,\ldots,e_{r-1}-e_r,2e_r`$ form a
base with the standard Cartan matrix of type $`C_r`$. For $`r=0`$ the
base is empty. The root system has no embedded subsystem of type $`G_2`$.

**Proof.** The linear isomorphism taking the given basis to the
coordinate basis of the real extension of the standard type $`C_r`$
root datum takes the given root set onto the standard root set.
A linear isomorphism of finite real root systems that carries roots
onto roots induces the corresponding isomorphism of root pairings.
Transport the standard base along the inverse isomorphism. Its Cartan
matrix and all root–coroot pairings are preserved. Every such pairing
in the standard datum has absolute value at most two, whereas an
embedded subsystem of type $`G_2`$ has a pairing equal to $`-3`$.
The simple roots of the standard datum have
the asserted coordinate expressions, so the inverse isomorphism
carries them to the indicated ordered roots. $`\square`$
