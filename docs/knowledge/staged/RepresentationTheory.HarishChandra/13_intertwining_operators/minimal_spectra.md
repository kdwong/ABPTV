---
id: unitary_shimura.minimal_spectra
title: The two full minimal radicals as spectral subspaces
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan
- unitary_shimura.restricted_perturbation
- harish_chandra.three_signs
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.MinimalSpectra
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.minimal_spectra
---

# The two full minimal radicals as spectral subspaces

**Proposition.** Suppose the positive and negative restricted weight
families $`N,M`$ together with the centralizer of the split embedding
$`A`$ span the algebra. For each interior $`x`$, their spans are respectively
the sums of eigenspaces of $`\mathrm{ad}A(x)`$ of strictly positive
and strictly negative real parts.

**Proof.** An interior direction takes strictly positive values on
positive restricted roots and strictly negative values on their
negatives. The split centralizer is contained in the kernel of
$`\mathrm{ad}A(x)`$. The three spectral subspace lemma gives
both equalities. $`\square`$
