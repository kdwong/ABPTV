---
id: harish_chandra.inner_dominant_cartan
title: Uniqueness of an inner conjugate in a closed real chamber
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inner_dominant_bound
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InnerDominantCartan
  declarations:
  - Langlands.HarishChandra.Jacquet.inner_dominant_cartan
---

# Uniqueness of an inner conjugate in a closed real chamber

**Theorem.** Let $`\mathfrak t`$ be a Cartan subalgebra of a
finite-dimensional complex semisimple Lie algebra and let $`B`$ be a
base of its roots. Suppose that $`H,H'\in\mathfrak t`$ are conjugate
by the inner group. Assume that every root takes real values on
$`H,H'`$ and every simple root takes nonnegative values on both.
Then $`H=H'`$.

**Proof.** Apply the extremal value inequality in both directions
to each fundamental weight. In the basis of simple coroots the
coordinates of $`H`$ and $`H'`$ therefore have equal real parts.
All roots take integral values on the simple coroots. Hence the real
parts of their values on $`H`$ and $`H'`$ agree. By reality the values
agree, and the simple roots span $`\mathfrak t^*`$. $`\square`$
