---
id: unitary_shimura.cell_nonvanishing
title: Nonvanishing on the Levi from the localized cells
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cell_filtration
- harish_chandra.jacquet_torsion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellNonvanishing
  declarations:
  - Langlands.RealCoveringGroups.Bruhat.HasCellFiltration.nonzero_inducing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nonvanishing on the Levi from the localized cells

**Proposition.** Suppose the localized cell filtration spans the
minimal torsion dual of $`D`$ using the minimal torsion dual of
the inducing module $`F`$. If $`D/\mathfrak uD\ne0`$, then
$`F/\mathfrak n_M F\ne0`$.

**Proof.** Otherwise $`\mathfrak n_M^j F=F`$ for all $`j`$, so
its torsion dual vanishes. Starting with the zero filtration
space, induction on the cells then gives the zero space at every
stage. Hence the torsion dual of $`D`$ vanishes. This is impossible
because it contains the dual of the nonzero quotient
$`D/\mathfrak uD`$. $`\square`$
