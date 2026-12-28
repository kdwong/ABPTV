---
id: harish_chandra.iwasawa_transport
title: Transport of the infinitesimal Iwasawa decomposition
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.iwasawa_grading
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaTransport
  declarations:
  - Langlands.HarishChandra.Osborne.IsIwasawa.transport
---

# Transport of the infinitesimal Iwasawa decomposition

**Lemma.** Let $`\phi`$ be a complex Lie algebra automorphism
of $`\mathfrak g`$ fixing the compact Lie algebra pointwise and
commuting with the adjoint action of $`K`$. Given an infinitesimal
Iwasawa decomposition $`(i,\mathfrak a,H,B)`$ with height vector
$`H`$ and finite spanning set $`B`$ for the minimal radical, the
quadruple $`(\phi i,\phi\mathfrak a,\phi H,\phi B)`$ is again
an infinitesimal Iwasawa decomposition.

**Proof.** The inverse image of a central element is central.
Transport its decomposition by $`\phi`$, using compact equivariance
for the invariant term. Apply $`\phi`$ to the Iwasawa sum and to
the spanning and root vector identities. The trace pairing is
invariant under automorphisms, so the two orthogonality conditions
are preserved. The split elements commute, and the adjoint
operators on them are conjugate to the original ones, so their
minimal polynomials remain square-free. In particular they
are semisimple. The compact sums of paired root vectors are
fixed. $`\square`$
