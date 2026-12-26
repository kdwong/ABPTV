---
id: unitary_shimura.original_cartan_center_bound
title: The original center bound for Cartan determinant two
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_weyl_invariance
- unitary_shimura.geometric_center_cartan_bound
- root_data.cartan_determinant_index
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanCenterBound
  declarations:
  - Langlands.RealCoveringGroups.exists_original_antiFixed_cartan_and_card_complexCenter_le_two
verification:
  alignment: pending
---

# The original center bound for Cartan determinant two

**Proposition.** Retain the group, geometric Borel, involution and
double cover of corrected [[result:5.1]]. Suppose that the splitting
Cartans on which the involution acts by negation have a common Cartan
type whose Cartan matrix has determinant two. Then there exists such a
splitting Cartan, and the center of the complex point group is finite of
order at most two.

**Proof.** Choose a compatible split maximal torus inside the given
Borel. The original root criterion identifies the torus Lie algebra
with a splitting Cartan negated by the involution. It gives the algebraic
root characters and coroot cocharacters, with their differentials and
nonzero adjoint weight vectors. Choose a root base of the specified
type. Its Cartan determinant equals two. The geometric Cartan
determinant bound proves the asserted finiteness and order bound.
$`\square`$
