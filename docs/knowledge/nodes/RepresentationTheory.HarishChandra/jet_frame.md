---
id: harish_chandra.jet_frame
title: Dual families for a nondegenerate bilinear form
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_action
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetFrame
  declarations:
  - Langlands.HarishChandra.Jet.exists_dual_pair
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Dual families for a nondegenerate bilinear form

**Lemma.** For a finite dimensional complex Lie algebra and a
bilinear form $`B`$ with zero left kernel, any basis $`e_i`$ admits
a family $`z_i`$ with
$`\sum_i B(z_i,X)e_i=X=\sum_i B(X,e_i)z_i`$ for all $`X`$.

**Proof.** The linear map $`B`$ into the dual space is an isomorphism
by equality of dimensions. Take for $`z_i`$ the preimages of the
coordinate forms. The first identity is the basis expansion.
Apply $`B`$ to the second and evaluate on the basis vectors. $`\square`$
