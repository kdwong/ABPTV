---
id: harish_chandra.tangent_functions
title: Identity derivations of an affine group
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.harish_chandra_modules
- harish_chandra.invariant_coefficient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.TangentFunctions
  declarations:
  - Langlands.HarishChandra.Orbit.tangent_ext
  - Langlands.HarishChandra.Orbit.tangent_product
  - Langlands.HarishChandra.Orbit.exists_tangent
---

# Identity derivations of an affine group

**Lemma.** A complex linear functional $`d`$ on the coordinate ring
of a complex affine group $`G`$ is evaluation at the identity of a
unique left invariant derivation if and only if

$$
d(fg)=f(1)d(g)+g(1)d(f)
$$

for every pair of regular functions $`f,g`$.

**Proof.** Evaluation at the identity is the counit, so the ordinary
product rule gives the displayed identity. Conversely this identity
makes $`d`$ a derivation into the residue field at the identity. Its
left invariant extension is $`(1\otimes d)\Delta`$. Evaluation at
the identity and left invariant extension are mutually inverse by
the counit identities and coassociativity. $`\square`$
