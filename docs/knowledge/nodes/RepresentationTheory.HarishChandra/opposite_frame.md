---
id: harish_chandra.opposite_frame
title: Geometric data for a regular grading of opposite minimal nilradicals
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.extremal_pair
- harish_chandra.compact_real_form
- harish_chandra.iwasawa_expansion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.OppositeFrame
  declarations:
  - Langlands.HarishChandra.Jacquet.OppositeFrame
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Geometric data for a regular grading of opposite minimal nilradicals

**Definition.** For the direction $`a`$ and a set $`N`$ spanning a minimal nilradical, choose commuting split directions $`H_i`$ commuting with $`a`$ and normalizing $`\mathrm{span}\thinspace N`$. Require $`a`$ also to normalize this span. Take compact directions $`Z_j`$ and a compact real form, and directions $`X_j`$ of weights $`-\alpha_j`$ for $`a`$ with $`\alpha_j\ge0`$, whose strictly negative members span the opposite nilradical. Choose the Iwasawa coordinates of $`a`$ relative to $`a`$ and of $`X_j`$ relative to zero, requiring nonnegative real split coordinates and real compact coordinates for the former on the real form, and an invertible compact coefficient matrix at the identity for the latter. Take an extremal pair for the specified directions.
