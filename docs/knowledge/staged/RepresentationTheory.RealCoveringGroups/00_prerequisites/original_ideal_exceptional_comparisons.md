---
id: unitary_shimura.original_ideal_exceptional_comparisons
title: Original compact comparisons in the exceptional component cases
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.original_ideal_cartan_type
  - unitary_shimura.original_ideal_weyl_transport
  - unitary_shimura.original_ideal_compact_root_reflection
  - unitary_shimura.exceptional_ideal_root_geometry
  - unitary_shimura.odd_type_b_generator_conjugacy
verification: {}
---

# Original compact comparisons in the exceptional component cases

Retain the original groups, fixed differential range, splitting Cartan,
normalized root homomorphisms, and prescribed fundamental ideal Cartan of
the original ideal comparison theorems. Suppose the ideal is simple and
its root system has type \(B_{2m+1}\), \(m\geq1\), or G2.

**Theorem.** Every original split generator is conjugate, up to sign, to
a noncompact imaginary coroot at the prescribed ideal Cartan by the original
connected compact group. Conversely, every noncompact imaginary coroot
there is conjugate, up to sign, to an original split generator.

**Proof.** In either type, choose the spanning strongly orthogonal family
containing a root of each length. Its simultaneous Cayley transform has
compact real Cartan and sends the selected coroots to the imaginary
multiples of the selected normalized compact generators. Conjugate this
Cartan to the prescribed one by the original compact group. Original Weyl
transport gives the first assertion for every root of either length.

In G2, use the intrinsic real triple with one-dimensional upper eigenspace.
Original compact split conjugacy puts its semisimple element in the original
split Cartan. Uniqueness of the normalized split triple identifies its
compact generator up to sign.

In odd B, long coroots satisfy the original long-coroot comparison. For a
short noncompact root, transport to the simultaneous Cayley Cartan. A
selected short root is already known to be noncompact. Every other short
root is equal, opposite, or has root difference from the selected short
root with Cartan integers two and one. The original compact difference-root
reflection sends the selected coroot to the prescribed short coroot.
Compose with the original Cartan conjugacy. \(\square\)

**Formal proof status.** Draft only; verification is deferred.
