---
id: harish_chandra.fixing_closure
title: The reductive closure of a compact stabilizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_fixing
- harish_chandra.group_embedding_properties
- harish_chandra.compact_reductive
- harish_chandra.closed_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.FixingClosure
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.fixing_closure
---

# The reductive closure of a compact stabilizer

**Theorem.** Let $`U`$ be the compact form of $`K`$, and let $`S`$
be a set of vectors of a rational representation $`\rho`$ of $`K`$.
The algebraic closure $`j:H\hookrightarrow K`$ of the pointwise
stabilizer $`C`$ of $`S`$ in $`U`$ is reductive. The group $`H`$ fixes
$`S`$ pointwise. Its vanishing ideal consists of the regular
functions vanishing on $`C`$. Every real compact direction whose
differential kills $`S`$ belongs to the image of $`dj`$.

**Proof.** The real stabilizer is compact. Its closure has a
surjective pullback and contains the real stabilizer as a dense
subgroup. Continuity of restricted functions follows by lifting
them, so the compact reductivity theorem applies. The equations
defining pointwise fixation are regular, hence persist on the
closure. The differentiation theorem for a compact stabilizer
and the tangent criterion for a closed embedding give the final
assertion. $`\square`$
