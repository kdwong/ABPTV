---
id: harish_chandra.canonical_compact_family
title: The normalized induction as a constant compact family
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.is_compact_family
- harish_chandra.compact_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.CanonicalCompactFamily
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.canonical_family
---

# The normalized induction as a constant compact family

**Lemma.** For a parabolic splitting, a compatible Levi pair module and a compact-invariant character vanishing on the compact Lie algebra, the normalized algebraic induction with its evaluation at the identity is a compact family over one point.

**Proof.** The right adjoint gives the normalized evaluation equation. The Iwasawa sum gives separation. Fullness on compact sections follows from the compact values theorem. Indeed on the compact intersection the character and half trace vanish, and on compact Levi translates they are invariant. $`\square`$
