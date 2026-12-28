---
id: harish_chandra.osborne_piece_action
title: The kernel and action on a single degree
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_piece
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsbornePieceAction
  declarations:
  - Langlands.HarishChandra.Osborne.piece_zero
  - Langlands.HarishChandra.Osborne.symbol_piece
  - Langlands.HarishChandra.Osborne.piece_sum
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The kernel and action on a single degree

**Lemma.** For $`v\in F_n`$ one has $`\iota_n(v)=0`$ if and only if $`v\in R_n`$. Also $`s(X)\iota_n(v)=\iota_{n+1}(\sigma(X)v)`$. For a finite family of vectors in $`F_n`$ their sum belongs to $`F_n`$ and its class is the sum of their classes.

**Proof.** A sequence supported in degree $`n`$ belongs to the denominator precisely when its value there belongs to $`R_n`$. The formula for $`s(X)`$ is the definition of the shift applied to such a sequence. The last assertion follows by linearity. $`\square`$
