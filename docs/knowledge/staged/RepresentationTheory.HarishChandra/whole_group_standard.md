---
id: harish_chandra.whole_group_standard
title: The Langlands quotient for induction from the whole group
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.identity_induction
- harish_chandra.identity_system
- harish_chandra.head_range
- harish_chandra.standard_finiteness
- harish_chandra.simple_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.WholeGroupStandard
  declarations:
  - Langlands.HarishChandra.Parabolic.whole_group_standard
---

# The Langlands quotient for induction from the whole group

**Theorem.** Let $`P=G`$ and let $`E`$ be any irreducible admissible module for the pair $`(\mathfrak g,K)`$. At each invariant twist annihilating $`\mathfrak k`$, normalized induction is irreducible. Its radical is zero and its socle is the whole representation. The identity is the long intertwining operator, spans the intertwining space, identifies the head with the socle, and satisfies all product relations.

**Proof.** By the identity induction proposition the result of induction is the scalar twist of $`E`$, with precisely the same invariant subspaces. Apply the identity system proposition. The kernel and range of the identity are respectively the greatest proper and least nonzero submodules. The statements on the head, socle and simple quotients follow. $`\square`$
