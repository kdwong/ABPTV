---
id: harish_chandra.compact_reductive
title: Reductivity of the algebraic closure of a compact group
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.reductive_mean
- harish_chandra.compact_mean_invariance
- unitary_shimura.compact_probability
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.CompactReductive
  declarations:
  - Langlands.HarishChandra.Jacquet.compact_reductive
---

# Reductivity of the algebraic closure of a compact group

**Proposition.** Let $`s:C\to H`$ be a homomorphism of a compact
Hausdorff group into a complex affine group. Suppose regular
functions on $`H`$ restrict to continuous functions on $`C`$ and
the image is Zariski dense. Then $`H`$ is reductive.

**Proof.** Integrate restricted regular functions against Haar
probability on $`C`$. The resulting functional preserves constants.
By the theorem on invariance of the compact mean, Zariski density
extends left invariance to $`H`$. Apply the preceding criterion.
$`\square`$
