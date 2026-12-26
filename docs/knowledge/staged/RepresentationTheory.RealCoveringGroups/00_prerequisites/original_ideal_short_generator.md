---
id: unitary_shimura.original_ideal_short_generator
title: Original compact comparison of a strictly short ideal generator
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_ideal_cartan_conjugacy
  - unitary_shimura.original_ideal_compact_rotations
  - unitary_shimura.original_ideal_weyl_transport
  - unitary_shimura.compact_short_coroot_of_cayley
  - root_data.cartan_root_pairing_transport
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealShortGenerator
  declarations:
    - Langlands.RealCoveringGroups.compact_ideal_short_generator_coroot_correspondence
verification: {}
---

# Original compact comparison of a strictly short ideal generator

Use the original groups, homomorphism, ideal, split Cartan, fundamental Cartan,
and normalized root homomorphisms of the original ideal long-coroot comparison.
Suppose that the original component is not of type \(G_2\), and let
\(S\) be a strongly orthogonal family of long split roots whose normalized
compact generators have self-centralizing span in the fixed algebra.

**Theorem.** For every strictly short split root \(\xi\), there are a
compact strictly short imaginary root \(\delta\) at the prescribed fundamental
Cartan and an element \(k\) of the original connected compact group such that
\[
\delta^\vee=\pm\operatorname{Ad}(p(k))(iZ_\xi).
\]
The root \(\delta\) has the same canonical length as \(\xi\).

**Proof.** Form the original simultaneous Cayley Cartan for \(S\).
The short-string lemma gives roots \(\gamma,\alpha\) and two members
of \(S\) whose rank-two plane contains \(\alpha\), with
\(\ell(\alpha)=\ell(\xi)\). The compact short-coroot construction
gives a compact imaginary root \(\beta\) there with
\[
\beta^\vee=\tfrac i2[Z_\gamma,Z_\alpha].
\]
The original compact quarter rotation sends \(Z_\alpha\) to the half
bracket. Equal-length Weyl transport sends the original \(Z_\xi\) to
\(\pm Z_\alpha\), again by an element of the original compact group.
Finally, the original ideal Cartan conjugacy carries the Cayley Cartan to
the prescribed fundamental Cartan. Root-pairing transport preserves the
compact sign, coroot, and canonical length. Multiplication of these three
original compact elements proves the required identity. Transport of any
longer root proves strict shortness at the prescribed Cartan. \(\square\)
