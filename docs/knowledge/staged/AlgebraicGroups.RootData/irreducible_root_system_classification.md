---
id: root_data.irreducible_root_system_classification
title: Classification of finite irreducible root systems
kind: theorem
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.IrreducibleRootClassification
  declarations:
    - Langlands.RootData.exists_unique_valid_dynkinType
    - Langlands.RootData.classifiedDynkinType_eq_of_base
    - Langlands.RootData.classifiedDynkinType_map
verification: {}
---

# Classification of finite irreducible root systems

Let $`R`$ be a characteristic-zero integral domain and let $`P`$ be a
finite nonempty irreducible reduced crystallographic root system over $`R`$.
A Dynkin type is one of
$`A_n,B_n,C_n,D_n,E_6,E_7,E_8,F_4,G_2`$. A type is called valid when
$`n\geq1`$ for $`A_n`$, $`n\geq2`$ for $`B_n`$, $`n\geq3`$
for $`C_n`$, or $`n\geq4`$ for $`D_n`$; the five exceptional types
are valid without an additional parameter. These conventions represent
$`B_2=C_2`$ by $`B_2`$.

Let $`\Delta`$ be a base of $`P`$. The base has Cartan type $`t`$
if there is a bijection from its simple-root indices to the nodes of the
standard Cartan matrix of $`t`$ identifying all Cartan integers. The
bijection is used for both rows and columns, without transposing the matrix.

**Theorem.** There exists a unique valid Dynkin type $`t`$ for which
$`\Delta`$ has Cartan type $`t`$. This type is independent of the base
and is preserved by every equivalence of root pairings.

**Proof.** Apply the finite-type Cartan-matrix classification to the Cartan
matrix of $`\Delta`$. Irreducibility makes its diagram connected.
The classification and uniqueness for standard Cartan matrices give the
unique valid type. The Weyl group is transitive on bases, and transport
of a base under a root-pairing equivalence preserves its Cartan matrix.
The last two assertions follow. $`\square`$

**Formal source.** The existing declarations are
`TauCeti.existsUnique_dynkinType`,
`RootPairing.Base.classifiedDynkinType_eq_classifiedDynkinType`, and
`RootPairing.Equiv.classifiedDynkinType_map`, in
[Tau Ceti, pinned source](https://github.com/TauCetiProject/TauCeti/blob/2b5dd6bd4220e96206255421178d4f5b51d963a0/TauCeti/LinearAlgebra/RootSystem/FiniteType/Classification.lean).
