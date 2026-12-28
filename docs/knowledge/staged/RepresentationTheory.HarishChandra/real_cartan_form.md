---
id: harish_chandra.real_cartan_form
title: Reality of the Killing form on real Cartan directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_killing_lengths
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealCartanForm
  declarations:
  - Langlands.HarishChandra.Jacquet.real_cartan_form
---

# Reality of the Killing form on real Cartan directions

**Lemma.** Suppose $`H,H'`$ lie in a complex Cartan subalgebra
of a semisimple Lie algebra and all roots take real values on
$`H`$ and on $`H'`$. Then $`\kappa(H,H')`$ is real.

**Proof.** The root space decomposition gives the formula
$`\kappa(H,H')=\sum_\alpha\alpha(H)\alpha(H')`$.
Every term is real. $`\square`$
