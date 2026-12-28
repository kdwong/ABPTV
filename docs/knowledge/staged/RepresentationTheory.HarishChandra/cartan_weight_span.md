---
id: harish_chandra.cartan_weight_span
title: Simultaneous weight vectors in the minimal nilradical
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_refinement
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanWeightSpan
  declarations:
  - Langlands.HarishChandra.Jacquet.IsCartanRefinement.weight_span
  - Langlands.HarishChandra.Jacquet.IsCartanRefinement.weight_family
---

# Simultaneous weight vectors in the minimal nilradical

**Lemma.** In a Cartan refinement, the image of the minimal
nilradical is spanned by a finite family of nonzero simultaneous
weight vectors for all the split directions.

**Proof.** Write $`j:\mathfrak s\to\mathfrak g`$ for the
semisimple inclusion and $`i`$ for the map of the minimal
nilradical. The inverse image $`j^{-1}(\mathrm{im}i)`$
is stable under the Cartan. It is therefore the sum of its
intersections with the generalized adjoint weight spaces
of $`\mathfrak s`$. These are ordinary weight spaces since
the Cartan acts semisimply. Each nonzero image of a vector
in one intersection is a simultaneous eigenvector for the
split directions. By refinement $`\mathrm{im}i`$ lies
in the image of $`j`$, so these nonzero images span the
whole nilradical image. Extract a finite spanning family by
finite dimensionality. $`\square`$
