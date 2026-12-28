---
id: unitary_shimura.cartan_presentation
title: Cartan and Iwasawa data with simple reflection representatives
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- harish_chandra.iwasawa_grading
- harish_chandra.compact_form
- harish_chandra.compact_real_form
- harish_chandra.cartan_refinement
- harish_chandra.inner_group
- unitary_shimura.split_variables
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation
---

# Cartan and Iwasawa data with simple reflection representatives

**Definition.** Fix a splitting $`A`$ of a parabolic with Levi $`\mathfrak l`$,
a central grading $`a`$ of the Levi and the restricted root system $`R`$
with base $`b`$ and Levi subset $`J`$. A Cartan presentation in this orientation
consists of the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]] together with the following choices.

* Iwasawa decompositions [[node:harish_chandra.iwasawa_grading]] of
the group and the Levi, with respective minimal nilradicals
$`\mathfrak u=\mathfrak n_A+\mathfrak u_M`$ and $`\mathfrak u_M`$.
Any spanning set of the minimal nilradical of the Levi is allowed.
Its split complement normalizes it, and the grading of $`\mathfrak u`$
belongs to the parabolic.

* A compact real form [[node:harish_chandra.compact_real_form]] with
compact directions transforming orthogonally under the compact algebraic
group as in [[node:harish_chandra.compact_form]]. Their differences
from the corresponding noncompact directions lie in the parabolic and
project into the normalizer of $`\mathfrak u_M`$.

The existence of the representatives is independent of any choice
of intertwining maps or wall parabolics.
