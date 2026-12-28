---
id: unitary_shimura.compatible_cartans
title: The coroot condition for compatible maximally split Cartans
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_cartan_orthogonal
- harish_chandra.ideal_killing
- harish_chandra.minimal_wall_levi
- harish_chandra.osborne_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompatibleCartans
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.split_representative_isometry
  - Langlands.RealCoveringGroups.StandardIntegral.split_reflection_isometry
  - Langlands.RealCoveringGroups.StandardIntegral.IsCorootProjection.of_compatible_cartans
---

# The coroot condition for compatible maximally split Cartans

**Lemma.** Let a semisimple ideal be embedded with complementary
centralizer, and let $`Z`$ be a family in its Cartan algebra.
Any element of the compact group acting on $`Z`$ by a simple
restricted reflection preserves the induced trace pairing on
the real split directions.

**Proof.** The trace form of the Cartan action on the ideal
is the restriction of the ambient Killing form. Conjugation
preserves this form. $`\square`$

**Proposition.** Let $`j:\mathfrak s\to\mathfrak g`$ be an
embedding of the semisimple ideal with complementary
centralizer. Let $`\mathfrak t`$ be a Cartan subalgebra of
$`\mathfrak s`$ equal to the sum of its compact directions
and the complexification of its real split directions.
Assume a compatible complex base, so that simple complex
roots restrict to zero or nonnegative multiples of positive
restricted roots, and every simple restricted root occurs.
Suppose the minimal parabolic has the prescribed Levi and a
wall Levi with reflection representative for every simple
restricted root. Then each simple complex coroot is a
nonnegative sum of simple restricted coroots modulo the
compact directions.

**Proof.** The Killing form on the ideal agrees with the
ambient form. The representatives act by adjoint
automorphisms of the ambient algebra, so they preserve the
induced form. By the compact orthogonality of the minimal
Levi the simple restricted coroots annihilate the compact
part. The restricted coroot lengths are positive, so the
orthogonal complement lemma identifies the annihilator of
the real split directions with the compact part. The result
now follows from the coroot restriction theorem. $`\square`$
