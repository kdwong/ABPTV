---
id: unitary_shimura.split_complex_cartan_type
title: Original real and complex Cartan types
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - root_data.cartan_type_integral_pairing_transport
  - unitary_shimura.highest_weight_spectral_comparison
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitComplexCartanType
  declarations:
    - Langlands.RealCoveringGroups.hasCartanType_cayleyCartan_iff
verification: {}
---

# Original real and complex Cartan types

Let $`L`$ be a finite-dimensional real Lie algebra with nondegenerate
Killing form. Let $`\mathfrak a`$ be a splitting Cartan subalgebra,
let $`c`$ be an automorphism of $`L_{\mathbb C}`$, and put
$`\mathfrak b=c(\mathfrak a_{\mathbb C})`$.

**Proposition.** For every Dynkin type $`t`$ and every choice of auxiliary
bases, the original real root system at $`\mathfrak a`$ has Cartan
type $`t`$ if and only if the original complex root system at
$`\mathfrak b`$ has Cartan type $`t`$.

**Proof.** The original Cayley root bijection preserves every integral
root-coroot pairing. Apply the integral-pairing transport proposition to
transport a real base to a complex base. Cartan type is independent of
the auxiliary base, so the conclusion holds for every complex base.
Apply the same proposition to the inverse root bijection for the converse.
$`\square`$
