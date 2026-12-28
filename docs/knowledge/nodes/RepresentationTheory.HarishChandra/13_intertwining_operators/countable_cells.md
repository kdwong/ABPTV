---
id: unitary_shimura.countable_cells
title: Countably many localized maps in each cell
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cell_filtration
- harish_chandra.countable_torsion
- harish_chandra.countable_annihilator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CountableCells
  declarations:
  - Langlands.RealCoveringGroups.Bruhat.HasCountableCellFiltration
  - Langlands.RealCoveringGroups.Bruhat.HasCountableCellFiltration.filtration
  - Langlands.RealCoveringGroups.Bruhat.HasCountableCellFiltration.finite
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Countably many localized maps in each cell

**Definition.** In the localized cell filtration, require in addition
that for each step there is a countable set of cell terms whose images
of the minimal Levi torsion dual suffice to span that step modulo
the preceding one.

**Proposition.** Suppose this condition holds, the minimal Levi
root operators span a finite-dimensional space, and the first
Levi quotient is finite dimensional. Then the ambient first
minimal quotient is finite dimensional.

**Proof.** The countably many maps give the usual spanning assertion
by inclusion. Their source, the Levi torsion dual, is countably
spanned, so by induction each filtration space lies in a countably
spanned subspace. In particular this holds for the annihilator of
the first minimal power. The finite codimension lemma applies.
$`\square`$
