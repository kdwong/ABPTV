---
id: harish_chandra.induction_compact_equiv
title: Identification of normalized induction with compact sections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_extension
- harish_chandra.compact_realization
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.InductionCompactEquiv
  declarations:
  - Langlands.HarishChandra.Parabolic.compact_equiv
  - Langlands.HarishChandra.Parabolic.full_compact_restriction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Identification of normalized induction with compact sections

**Theorem.** Let $`P`$ be a parabolic with Levi $`M`$, and let
$`H\to K`$ be the compact inclusion. Give $`E`$ the normalized
$`\mathfrak p`$-action $`d_{\mathfrak p}`$ with parameter $`\nu`$.
Assume $`\mathfrak g=\mathfrak p+\mathfrak k`$, covariance of
$`d_{\mathfrak p}`$ under $`H`$ and agreement of the actions on
$`\mathfrak p\cap\mathfrak k`$ as in the
[[node:harish_chandra.compact_extension|infinitesimal extension theorem]].
The space of regular compact sections with its resulting Lie action
is isomorphic as a $`(\mathfrak g,K)`$-module to normalized algebraic
induction. The isomorphism carries each section $`f`$ to the unique
induced vector whose compact restriction is $`f`$.

**Proof.** Extend the right action on compact sections by the
infinitesimal extension theorem and apply Frobenius reciprocity to
evaluation. This map carries the compact translates of $`f`$ to vectors
whose evaluations are the values of $`f`$. Compact translates separate
the sections and every regular section occurs. The
[[node:harish_chandra.compact_realization|comparison theorem]] gives
bijectivity. $`\square`$

**Corollary.** Every regular compact section is the restriction of a
vector of normalized induction.

**Proof.** Apply the isomorphism to the given section. $`\square`$
