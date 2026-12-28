---
id: unitary_shimura.original_ideal_cartan_type
title: Type and lengths at the prescribed original ideal Cartan
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.original_ideal_long_coroot_comparison
  - unitary_shimura.split_complex_cartan_type
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealCartanType
  declarations:
    - Langlands.RealCoveringGroups.exists_rootEquiv_prescribed_ideal_fundamentalCartan
verification: {}
---

# Type and lengths at the prescribed original ideal Cartan

Retain the original groups, homomorphism, nonzero ideal, split Cartan,
prescribed fundamental Cartan and normalized root homomorphisms of the
original ideal long-coroot comparison. Assume that the split root set
is nonempty.

**Proposition.** The splitting real root system and the complex root system
of the prescribed fundamental Cartan admit a bijection preserving the original
canonical root lengths. For every Dynkin type and every pair of auxiliary
bases, the two Cartan-type assertions are equivalent.

**Proof.** Choose an original split root of maximal length. Its pure
fundamental Cayley construction gives an original fundamental Cartan in
the ideal. The original compact ideal Cartan conjugacy carries this Cartan
to the prescribed one. Compose the Cayley automorphism with the complexified
actual ideal adjoint automorphism. This gives an actual complex automorphism
carrying the original splitting Cartan complexification to the prescribed
fundamental Cartan complexification. Apply the original Cayley root-length
comparison and the real-to-complex Cartan-type comparison to this same
automorphism. $`\square`$
