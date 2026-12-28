---
id: harish_chandra.real_tangent_conjugation
title: The real span of the compact directions is invariant under conjugation
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.tangent_functions
- harish_chandra.compact_form_restriction
- harish_chandra.compact_directions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealTangentConjugation
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.real_curve_span
  - Langlands.HarishChandra.Jacquet.CompactRealForm.real_conjugate_span
---

# The real span of the compact directions is invariant under conjugation

**Lemma.** Let $`K_0`$ be a compact real form of an affine group $`K`$ with real directions $`Z_j`$, and suppose that the $`Z_j`$ span its complex Lie algebra over $`\mathbb C`$. Every tangent vector at the identity to a real curve in $`K_0`$, in the sense of differentiation of all regular functions, lies in the real span of the $`Z_j`$. This real span is stable under the adjoint action of $`K_0`$.

**Proof.** Suppose $`Y=\sum_j c_j Z_j`$ is such a tangent vector. For a regular function $`f`$ choose a regular function $`g`$ whose restriction is the complex conjugate of the restriction of $`f`$. Then differentiation along the given curve gives $`Y(g)=\overline{Y(f)}`$ at the identity. The same relation holds for all $`Z_j`$ by the tangent curves of the compact real form. Thus $`Y(f)=\sum_j\overline{c_j} Z_j(f)`$ for every $`f`$. Tangent vectors are determined by these values. Averaging the two expressions for $`Y`$ proves the first assertion. For the second, conjugate the curve of each $`Z_j`$ by an element of $`K_0`$ and apply the first assertion. $`\square`$
