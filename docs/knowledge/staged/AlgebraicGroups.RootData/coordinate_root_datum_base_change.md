---
id: root_data.coordinate_root_datum_base_change
title: Field realizations of integral coordinate root data
kind: proposition
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.irreducible_root_system_classification
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.CoordinateRootDatumBaseChange
  declarations:
    - Langlands.RootData.isReduced_of_abs_pairing_le_two
    - Langlands.RootData.isRootSystem_coordinateBaseChange_of_card_support
    - Langlands.RootData.hasCartanType_coordinateBaseChange
    - Langlands.RootData.nonempty_equiv_coordinateBaseChange_of_hasCartanType
verification: {}
---

# Field realizations of integral coordinate root data

Let \(K\) be a characteristic-zero field. Let \(I\) and \(J\) be
finite sets and let \(Q\) be an integral root datum indexed by \(J\)
on the two lattices \(\mathbb Z^I\), paired by the dot product. Write
\(Q_K\) for its entrywise scalar extension to \(K^I\), retaining the
original root indices and reflection permutations.

**Proposition.** Suppose that a base \(\Delta_Q\) of \(Q\) has
\(|I|\) simple roots. Then \(Q_K\) is a root system. Its transported
base has the same Cartan matrix and Cartan type as \(\Delta_Q\).
If every Cartan integer of \(Q\) has absolute value at most two, then
\(Q\) and \(Q_K\) are reduced.

If \(P\) is a finite reduced crystallographic root system over \(K\)
and a base of \(P\) has the same Cartan type as \(\Delta_Q\), then
\(P\) is equivalent to \(Q_K\) as a root pairing.

**Proof.** The transported simple roots and simple coroots are linearly
independent, since entrywise scalar extension preserves their independence.
Each family has cardinality \(|I|=\dim_K K^I\), so each is a basis.
The roots and coroots consequently span their full respective spaces.
Entrywise scalar extension preserves the Cartan integers.

If two roots are linearly dependent, the product of their two Cartan
integers is four. The absolute bound of two implies that these integers
are either both two or both minus two. The roots are therefore equal or
opposite. This proves reducedness, which passes to the scalar extension.
The final assertion is the existing equivalence theorem for root systems
with bases of the same Cartan type. \(\square\)
