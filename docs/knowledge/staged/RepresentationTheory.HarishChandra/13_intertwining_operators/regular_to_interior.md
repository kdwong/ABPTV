---
id: unitary_shimura.regular_to_interior
title: A regular split direction has a translate in the open chamber
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_interior
- unitary_shimura.split_variables
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RegularToInterior
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.translate_to_closed_chamber
  - Langlands.RealCoveringGroups.StandardIntegral.regular_to_interior
---

# A regular split direction has a translate in the open chamber

**Lemma.** Let $`R`$ be a finite real root system with base $`b`$.
For every real linear form $`x`$ on the weight space there exists
$`w`$ in the Weyl group with $`x(w\alpha)\geq0`$ for every simple
root $`\alpha`$. If $`x`$ satisfies
$`x(\alpha)\ne0`$ for each root, then there exists $`w`$ in the Weyl
group such that $`x(w\alpha)>0`$ for every simple root $`\alpha`$.

**Proof.** Choose $`\lambda`$ such that
$`\langle\lambda,\alpha_i^\vee\rangle=1`$ on every simple coroot.
This is possible by the basis theorem and the perfect pairing.
Choose $`w`$ maximizing $`x(w\lambda)`$ on the finite orbit.
For each simple reflection $`s_i`$, comparison with $`ws_i`$ gives
$`x(w\alpha_i)\ge0`$. Regularity makes this inequality strict. $`\square`$
