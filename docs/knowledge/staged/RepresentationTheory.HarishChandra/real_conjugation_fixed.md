---
id: harish_chandra.real_conjugation_fixed
title: Real vectors and the canonical conjugation
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_conjugation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealConjugation
  declarations:
  - Langlands.HarishChandra.realConjugation_tmul
  - Langlands.HarishChandra.realConjugation_involutive
  - Langlands.HarishChandra.realConjugation_fixed
  - Langlands.HarishChandra.realConjugation_lie
---

# Real vectors and the canonical conjugation

**Lemma.** Canonical conjugation is an involution. Its fixed set equals the image of $`v\mapsto 1\otimes v`$. For a real Lie algebra, canonical conjugation preserves the bracket of its complexification.

**Proof.** The first assertion follows by applying conjugation twice on pure tensors. For any tensor $`w`$, the sum $`w+\sigma w`$ belongs to the image of $`V`$, by additivity and the identity $`z+\overline z=2\mathrm{Re}z`$. If $`\sigma w=w`$ then $`w`$ belongs to this image by division by $`2`$. The converse holds by the formula on pure tensors. For the last assertion, expand on pure tensors and apply $`\overline{zz'}=\overline z\thinspace\overline{z'}`$. $`\square`$
