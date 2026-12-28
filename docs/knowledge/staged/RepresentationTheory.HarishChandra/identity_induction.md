---
id: harish_chandra.identity_induction
title: Normalized induction for the whole group
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.is_compact_family
- harish_chandra.pair_projection
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.IdentityInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.halfTrace_identity
  - Langlands.HarishChandra.Parabolic.identity_compact_family
---

# Normalized induction for the whole group

**Proposition.** Let $`(\tau,d)`$ be any module of an algebraic Harish-Chandra pair $`(\mathfrak g,K)`$. Let $`\nu_z`$ be a family of invariant characters vanishing on $`\mathfrak k`$. Normalized induction from the whole group is realized on the inducing space with compact action $`\tau`$, differential $`d+\nu_z1`$ and evaluation the identity.

**Proof.** The kernel of the Levi projection is zero, so the half trace is zero. The invariance and the vanishing on $`\mathfrak k`$ give compatibility of the twist with the compact action and its differential. Each compact section is of the form $`k\mapsto\tau(k)v`$, where $`v`$ is its value at $`1`$. This proves fullness and separation. $`\square`$
