---
id: unitary_shimura.cell_filtration
title: Spanning a Bruhat filtration by localized tensor products
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cell_action
- unitary_shimura.bruhat_expansion
- unitary_shimura.transverse_weight
- unitary_shimura.inversion_degrees
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellFiltration
  declarations:
  - Langlands.RealCoveringGroups.Bruhat.IsCellTerm
  - Langlands.RealCoveringGroups.Bruhat.HasCellFiltration
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Spanning a Bruhat filtration by localized tensor products

**Definition.** In the notation of the shifted Levi maps, let $`L\subseteq D^*`$ and let $`U_0\subseteq D`$ be the evaluation kernel. A cell term modulo $`L`$ is a linear map $`j:E^*\to D^*`$ of the following form.

Choose a minimal representative $`w`$ for a coset modulo the Levi Weyl group. In the separate algebras $`R_i`$ take units $`e_i`$ with $`[h_i,e_i]=r_i\ell(\alpha_i)e_i`$, where $`r_i`$ is positive integral. Require the inversion directions and total multiplicities of the inversion degree lemma. Let $`u`$ be a word in transverse generators as in the transverse weight lemma. Take a multilinear map $`J`$ satisfying the cell action identity with $`B=-A^t`$, $`C=-H_{\ell\circ w}^t`$, the Levi torsion subspace, and $`\mathrm{Re}c=\ell(w(\xi-\rho_m+\rho_M))`$. Set

$$
 j(f)=J((e_i^{-1-k_i})_i,u,f)\qquad(k_i\ge 0).
$$

For $`w=1`$ the value on the empty word must belong to $`L+U_0^\perp`$ for every Levi torsion functional.

**Definition.** A cell filtration is a finite increasing sequence of $`B`$-stable subspaces beginning at zero and ending in a subspace containing the full minimal torsion dual. Modulo each preceding space the next space is spanned, or contained in the span, of values of cell terms on Levi torsion. This condition requires no choice of an eigenbasis for the Levi module.
