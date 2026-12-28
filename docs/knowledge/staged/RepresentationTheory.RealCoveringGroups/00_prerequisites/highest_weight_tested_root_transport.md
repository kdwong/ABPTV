---
id: unitary_shimura.highest_weight_tested_root_transport
title: Original tested coroots under Cartan conjugacy
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - root_data.lie_equiv_cartan_roots
  - root_data.cartan_root_pairing_transport
  - unitary_shimura.highest_weight_tested_roots
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightTestedRootTransport
  declarations:
    - Langlands.RealCoveringGroups.image_levelCorootSet_eq_of_lieEquiv
verification: {}
---

# Original tested coroots under Cartan conjugacy

Let $`L`$ be a finite-dimensional complex Lie algebra with nondegenerate
Killing form. Let $`\mathfrak a,\mathfrak b`$ be Cartan subalgebras
in the same original component. Let $`c,\Theta`$ be automorphisms of
$`L`$ such that $`c(\mathfrak a)=\mathfrak b`$ and
$`c\Theta=\Theta c`$. Choose arbitrary auxiliary bases of the two
ambient root systems, and define their tested coroot sets by the original
componentwise rule.

**Proposition.** The automorphism $`c`$ carries the original tested
coroot set at $`\mathfrak a`$ onto the original tested coroot set at
$`\mathfrak b`$.

**Proof.** The actual Cartan transport induces an equivalence of the two
original root pairings. Cartan type is preserved by this equivalence and
does not depend on the auxiliary base. Hence the exceptional condition
of odd type $`B`$ or type $`G_2`$ is preserved. Commutation with
$`\Theta`$ preserves the compact and noncompact root-space signs.
The original canonical root lengths are also preserved, and the root
bijection consequently preserves both maximal length and strict shortness.
Every defining alternative in the tested root set is therefore preserved.
The actual coroot transport gives the required equality of coroot sets.
$`\square`$

**Extension to original inclusion equivalences.** The same assertion holds
for a Lie isomorphism between two original Lie algebras, with their two
intertwined involutions and original Cartan pairs. Apply the original
root-pairing isomorphism and transport the same signs and canonical coroots.
