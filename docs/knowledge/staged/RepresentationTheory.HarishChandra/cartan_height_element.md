---
id: harish_chandra.cartan_height_element
title: The element representing root height
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.CartanHeightElement
  declarations:
  - Langlands.HarishChandra.Jacquet.cartan_height_element
---

# The element representing root height

**Lemma.** If $`\mathfrak t`$ is a Cartan subalgebra of a finite-dimensional
complex semisimple Lie algebra and $`B`$ is a base of its roots, there
is an element $`H_B`$ with $`\alpha(H_B)=\mathrm{ht}_B(\alpha)`$
for every root $`\alpha`$. All these values are nonzero and the positive
ones are precisely those of positive roots.

**Proof.** The simple roots form a basis of $`\mathfrak t^*`$. The sum
of the corresponding coordinates is evaluation at an element of
$`\mathfrak t`$ by biduality. Use the integral simple-root expansion
of each root and the definition of height. $`\square`$
