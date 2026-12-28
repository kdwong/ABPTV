---
id: harish_chandra.gallery_factorization
title: Reduced products from the two extreme chambers
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.standard_system
- harish_chandra.gallery_nonzero
- harish_chandra.gallery_normalization
- harish_chandra.gallery_intervals
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GalleryFactorization
  declarations:
  - Langlands.HarishChandra.gallery_factorization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Reduced products from the two extreme chambers

**Theorem.** Suppose that a finite set of chambers with first and last elements $`s,t`$ is ordered by inclusion of the finite sets of negative walls. Suppose that every interval admits a chain crossing one wall at each step. Let $`\pi_i`$ be families on the same countably spanned, rational and admissible compact representation of a reductive group. Suppose that each is generically irreducible in direction $`w`$, that the two extreme actions have polynomial coefficients and that each adjacent increasing interval admits a gallery value. The distinct normalized wall forms take value $`1`$ on $`w`$. Suppose that the morphism space from the first to the last module at $`x`$ is spanned by a map with greatest proper kernel and least nonzero image. Then a system of normalized standard operators exists.

**Proof.** Compose adjacent values along the chains. By the nonvanishing theorem every product between the two extremes is nonzero. Extend any interval to a complete gallery and apply simultaneous normalization. The finite family of normalized values admits a common rational cocycle by the regular specialization theorem. $`\square`$
