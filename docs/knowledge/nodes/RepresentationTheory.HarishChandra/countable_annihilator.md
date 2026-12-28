---
id: harish_chandra.countable_annihilator
title: Finite codimension from a countably spanned annihilator
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.shift_functional
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableAnnihilator
  declarations:
  - Langlands.HarishChandra.finite_of_countable_annihilator
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite codimension from a countably spanned annihilator

**Lemma.** Let $`U\subseteq V`$ be complex vector spaces.
If $`U^\perp\subseteq V^*`$ is contained in a countably
spanned subspace, then $`V/U`$ is finite dimensional.

**Proof.** Otherwise choose vectors of $`V`$ representing
a countably infinite subset of a basis of $`V/U`$.
Evaluation at these vectors maps $`U^\perp`$ onto
$`\mathbb C^\mathbb N`$, by prescribing the values on the
chosen basis vectors and zero elsewhere. The image of a
countably spanned subspace is countably spanned, whereas the
sequences $`(1,z,z^2,\ldots)`$, $`z\in\mathbb C`$, are linearly
independent by the Vandermonde determinant. This is impossible.
$`\square`$
