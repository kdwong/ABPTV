---
id: unitary_shimura.symplectic_matrix_killing
title: Killing form and Lie algebra comparison in type C
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
- AlgebraicGroups.RootData
uses:
- unitary_shimura.symplectic_matrix_cartan
- unitary_shimura.symplectic_matrix_root_system
- root_data.split_cartan_lie_basis
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixKilling
  declarations:
  - Langlands.RealCoveringGroups.center_sp_eq_bot
  - Langlands.RealCoveringGroups.isKilling_sp
  - Langlands.RealCoveringGroups.exists_lieEquiv_sp_map_cartan_of_hasCartanType
verification:
  alignment: pending
---

# Killing form and Lie algebra comparison in type C

**Proposition.** The standard real symplectic matrix Lie algebra has
zero center and nondegenerate Killing form.

**Proof.** A central matrix normalizes the diagonal Cartan, so it is
diagonal. Write its paired diagonal entries as $`h_i,-h_i`$. Its bracket
with the matrix unit from the second occurrence of $`i`$ to the first
has the entry $`2h_i`$ at that position. This matrix unit belongs to the
symplectic Lie algebra, so centrality forces $`h_i=0`$ for every $`i`$.

Negative transpose preserves the symplectic Lie algebra and defines
an involutive automorphism. In the defining faithful matrix
representation it acts by negative transpose, so the twisted Killing
form is positive definite on the derived algebra. It follows that
the solvable radical is central and hence zero. Cartan's criterion
gives nondegeneracy of the Killing form. $`\square`$

**Corollary.** Let $`\mathfrak g`$ be a finite-dimensional simple real Lie
algebra with a splitting Cartan whose root system admits a base of
type $`C_r`$. Then there is a Lie algebra isomorphism
$`\mathfrak g\simeq\mathfrak{sp}(2r,\mathbb R)`$ carrying the given
Cartan onto the diagonal Cartan.

**Proof.** The diagonal symplectic Cartan is splitting, and its root
system has a base of type $`C_r`$. The proposition and the comparison
of Lie algebras with matching Cartan types give the assertion.
$`\square`$
