---
id: harish_chandra.real_parabolic_sum
title: The real parabolic decomposition from the complex sum
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_linear_sum
- harish_chandra.parabolic_real_structure
- harish_chandra.real_half_trace
- harish_chandra.real_conjugation_fixed
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RealParabolicSum
  declarations:
  - Langlands.HarishChandra.real_inclusion
  - Langlands.HarishChandra.Parabolic.Opposite.real_parabolic_sum
---

# The real parabolic decomposition from the complex sum

**Theorem.** A complex-linear inclusion of complexified vector spaces carrying real directions to real directions commutes with the two conjugations. Consider now a real grading of a complexified Lie algebra and opposite parabolics with common Levi inclusion defined over the reals. Let $`(Z_j)`$ span the complex compact algebra and have real images in the ambient Lie algebra. Then every real element is a sum of a real parabolic element and a real linear combination of those images. The Levi projection of a real parabolic element is real and its half-trace is real.

**Proof.** Check commutation with conjugation first on real directions and extend by conjugate linearity. Apply the proposition on stability of the parabolic and its projection. For each real element, expand the compact term of the complex sum in the $`Z_j`$ and take real parts by the lemma. The assertion about the half-trace follows from the real structure on the radical. $`\square`$
