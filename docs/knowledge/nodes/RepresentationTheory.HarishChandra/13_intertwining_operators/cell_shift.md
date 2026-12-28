---
id: unitary_shimura.cell_shift
title: The shift of each localized monomial modulo the lower cells
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cell_filtration
- unitary_shimura.cell_commutator
- unitary_shimura.transverse_weight
- unitary_shimura.inversion_degrees
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellShift
  declarations:
  - Langlands.RealCoveringGroups.Bruhat.IsCellTerm.shift
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The shift of each localized monomial modulo the lower cells

**Proposition.** Let $`j`$ be a cell term modulo $`L`$ and $`T`$ the Levi torsion subspace. Then either $`j(T)\subseteq L+U_0^\perp`$ or $`j`$ is a shifted Levi map modulo $`L+U_0^\perp`$ in the sense of the Bruhat expansion.

**Proof.** If $`w=1`$ and the transverse word is empty, use the order-zero condition. Otherwise the transverse weight lemma supplies a sum $`\gamma`$ of positive roots, and the inversion degree lemma supplies a further sum $`\eta`$ of positive roots. The scalar for the localized tensor is

$$
 \delta=c-\ell(\gamma)-\ell(d_w)-\ell(\eta).
$$

The cell commutator lemma gives the required identity modulo $`L`$. The coefficients of $`\beta=\gamma+\eta`$ are nonnegative and supported on positive roots. When $`w=1`$ the nonempty transverse word gives a strictly positive coefficient outside the Levi. These are exactly the required conditions on a shifted Levi map. $`\square`$
