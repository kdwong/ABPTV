---
id: harish_chandra.compact_family
title: Normalized induction on one space of compact sections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_values
- harish_chandra.compact_frobenius
- harish_chandra.parabolic_characters
- harish_chandra.compact_extension
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.CompactFamily
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.compact_family
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalized induction on one space of compact sections

Fix a parabolic splitting, a Levi compact action $`\tau`$ on $`E`$,
a family $`d_z`$ making $`(E,\tau,d_z)`$ a Levi pair module, and
Levi characters $`\nu_z`$ invariant under $`H`$ and zero on $`\mathfrak h`$.

**Theorem.** On the one space of regular $`\tau`$-equivariant
sections on $`K`$ there is a family of pair actions $`\sigma_z`$
realizing all normalized inductions. The evaluation $`q`$ is independent
of $`z`$. It satisfies

$$
 q\sigma_z(Y)=(d_z(rY)+\nu_z(rY)+\rho_P(Y))q
 \quad(Y\in\mathfrak p).
$$

Each realization admits an isomorphism to algebraic induction
identifying $`q`$ with the counit.

**Proof.** The compact intersection and conjugation identities
for the half trace give the hypotheses for extension of compact
sections at each parameter. Apply the existence and uniqueness
theorem for the infinitesimal action. The resulting compact values
separate sections and include every regular equivariant section,
so compact Frobenius reciprocity gives the required isomorphism.
$`\square`$
