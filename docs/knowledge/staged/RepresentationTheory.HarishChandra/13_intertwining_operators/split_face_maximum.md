---
id: unitary_shimura.split_face_maximum
title: Equality in the fundamental weight inequalities on a face
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_face_zero
- unitary_shimura.split_cartan_maximum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitFaceMaximum
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.face_maximum
---

# Equality in the fundamental weight inequalities on a face

**Proposition.** Let $`A:X^*\to\mathfrak g`$ be the real split
inclusion. Let $`x`$ lie in the relative interior of a face and
suppose that a real compact element $`k`$ fixes $`A(x)`$. For every
$`y`$ in the linear span of the face and every fundamental weight
direction $`A(d_i)`$,

$$
 \kappa(A(d_i),\mathrm{Ad}(k)^{-1}A(y)-A(y))=0.
$$

**Proof.** The difference between the fundamental weight at the
original point and its value on the translate is a real linear
functional on the split directions. It is nonnegative on the open
chamber by the compact maximum theorem and zero at $`x`$ by the
stabilizer condition. The supporting functional lemma gives
vanishing on the span of the face. Reality on the compact orbit
gives the asserted complex equality. $`\square`$
