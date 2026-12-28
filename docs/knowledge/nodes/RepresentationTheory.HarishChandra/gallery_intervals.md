---
id: harish_chandra.gallery_intervals
title: Galleries on intervals of separating sets
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.gallery_value
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.GalleryIntervals
  declarations:
  - Langlands.HarishChandra.IsGalleryValue.interval_comp
  - Langlands.HarishChandra.gallery_interval
  - Langlands.HarishChandra.gallery_interval_nonzero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Galleries on intervals of separating sets

**Proposition.** Index chambers by their sets of separating walls $`C_i`$. For $`C_i\subseteq C_j\subseteq C_k`$, gallery values on $`(i,j)`$ and $`(j,k)`$ compose to a gallery value on $`(i,k)`$. If every comparable pair is joined by a sequence adding one wall at a time and every such step has a gallery value, then every interval has one. Suppose also there are a first chamber $`s`$ and a last chamber $`t`$. If all gallery values from $`s`$ to $`t`$ are nonzero, all gallery values on every interval are nonzero.

**Proof.** The consecutive differences are disjoint and have union $`C_k\setminus C_i`$. Use induction on an increasing gallery. Finally extend any interval on both ends to obtain a gallery from $`s`$ to $`t`$. A zero on the interval would give a zero on the full gallery. $`\square`$
