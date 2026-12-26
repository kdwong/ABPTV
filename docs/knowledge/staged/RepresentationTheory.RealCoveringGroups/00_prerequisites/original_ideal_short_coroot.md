---
id: unitary_shimura.original_ideal_short_coroot
title: Original compact converse for a strictly short ideal coroot
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.original_ideal_short_generator
  - unitary_shimura.original_ideal_compact_rotations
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

# Original compact converse for a strictly short ideal coroot

Retain the original groups, ideal, normalized root homomorphisms, and
self-centralizing all-long family of the strictly short ideal generator
theorem. In particular, the original component is not of type \(G_2\).

**Theorem.** For every compact strictly short imaginary root \(\delta\)
at the prescribed fundamental Cartan of the original ideal, there are an
original split root \(\alpha\) of the same canonical length and an element
\(k\) of the original connected compact group such that
\[
\delta^\vee=\pm\operatorname{Ad}(p(k))(iZ_\alpha).
\]

**Proof.** Use the original compact ideal Cartan conjugacy to carry the
simultaneous Cayley Cartan to the prescribed fundamental Cartan. Pull
\(\delta\) back through its actual root-pairing equivalence. The
resulting Cayley root is still compact and strictly short, with unchanged
canonical length. Its original root-space sign makes its root functional
invariant under the involution on that Cartan.

The pure short-coroot description at the Cayley Cartan gives original
split roots \(\alpha,\gamma\) such that
\[
\delta_0^\vee=\pm\tfrac i2[Z_\gamma,Z_\alpha],
\qquad [Z_\gamma,[Z_\gamma,Z_\alpha]]=-4Z_\alpha,
\]
and \(\ell(\alpha)=\ell(\delta_0)\). The original compact ideal
quarter rotation carries \(Z_\alpha\) to the half bracket. Compose it
with the original Cartan-conjugating element and transport the canonical
coroot. This proves the displayed identity and the length assertion.
\(\square\)
