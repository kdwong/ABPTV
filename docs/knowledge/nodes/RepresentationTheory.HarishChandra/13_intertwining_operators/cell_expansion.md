---
id: unitary_shimura.cell_expansion
title: The Bruhat expansion from localized tensors
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cell_filtration
- unitary_shimura.cell_shift
- unitary_shimura.bruhat_expansion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellExpansion
  declarations:
  - Langlands.RealCoveringGroups.Bruhat.HasCellFiltration.expansion
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Bruhat expansion from localized tensors

**Theorem.** Suppose $`A`$ preserves the kernel $`U_0`$ of evaluation. A cell filtration implies the Bruhat expansion by shifted Levi maps.

**Proof.** Enlarge each filtration space $`F_i`$ to $`F_i+U_0^\perp`$. This is stable under $`-A^t`$, and the initial space is $`U_0^\perp`$. Consider a cell term contributing to the next space. By the shift proposition its image on the torsion subspace either lies in the enlarged preceding space or occurs among the shifted Levi maps. Taking spans gives the required inclusion in every degree. $`\square`$
