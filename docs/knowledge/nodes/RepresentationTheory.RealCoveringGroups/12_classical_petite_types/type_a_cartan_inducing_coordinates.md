---
id: unitary_shimura.type_a_cartan_inducing_coordinates
title: Cartan coordinates for normalized type A induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_matrix_cartan_involution
- unitary_shimura.type_a_matrix_diagonal_root_spaces
- unitary_shimura.type_a_matrix_casimir
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACartanInducingCoordinates
  declarations:
  - Langlands.RealCoveringGroups.typeAMatrixRoot_comp_coordinates
  - Langlands.RealCoveringGroups.typeAMatrixCoordinates_coroot
  - Langlands.RealCoveringGroups.typeAMatrixPositiveRoots_eq_image
verification:
  alignment: pending
---

# Cartan coordinates for normalized type A induction

**Proposition.** Let $D$ identify a real Lie algebra with the full
real matrix Lie algebra, let $\mathfrak a$ be the inverse image of
the diagonal subalgebra, and let $c:\mathfrak a\to\mathbb R^J$ be the
diagonal coordinate isomorphism. The root
$\alpha(H)=D(H)_{ii}-D(H)_{jj}$ becomes $x\mapsto x_i-x_j$ after
composition with $c^{-1}$. The element with matrix $E_{ii}-E_{jj}$
maps under $c$ to $e_i-e_j$.

If $J$ is ordered and positivity is defined by an element whose
diagonal entries strictly decrease, the image of the positive
roots under composition with $c^{-1}$ is the finite set of coordinate
forms $x\mapsto x_i-x_j$ for $i<j$ used in normalized induction.

**Proof.** The first two statements are evaluations of the diagonal
coordinate map. For the last statement, the root classification
expresses every root by an ordered pair of distinct coordinates.
Its value on the specified diagonal element is positive exactly
when the first coordinate precedes the second. Conversely, every
such ordered pair defines a root with positive value. $\square$
