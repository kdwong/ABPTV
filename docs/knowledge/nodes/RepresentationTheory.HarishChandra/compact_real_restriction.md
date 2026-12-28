---
id: harish_chandra.compact_real_restriction
title: Restriction, supremum seminorm and compact mean
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.harish_chandra_modules
- harish_chandra.compact_density
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactRealRestriction
  declarations:
  - Langlands.HarishChandra.Jacquet.compactRestriction
  - Langlands.HarishChandra.Jacquet.compactSup
  - Langlands.HarishChandra.Jacquet.compactMean
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Restriction, supremum seminorm and compact mean

**Definition.** Given a homomorphism $\iota:L\to K$ from a compact Hausdorff group such that each regular function restricts continuously, put $r(f)=f\circ\iota$, $p(f)=\|r(f)\|_\infty$ and $m(f)=\int_L r(f)\,d\mu$ for a finite Borel measure $\mu$.
