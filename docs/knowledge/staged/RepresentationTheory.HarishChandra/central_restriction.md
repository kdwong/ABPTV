---
id: harish_chandra.central_restriction
title: Restriction of an algebraic pair module to the section
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_part
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralRestriction
  declarations:
  - Langlands.HarishChandra.IsCentralSplitting.restrict
  - Langlands.HarishChandra.IsCentralSplitting.restrict_character
  - Langlands.HarishChandra.central_simple_restrict
---

# Restriction of an algebraic pair module to the section

**Lemma.** Let $`r,j`$ give a central splitting and let $`(\tau,d_1)`$ be a module of the larger pair. Then $`(\tau,d_1\circ j)`$ is a module of the smaller pair. Compatible characters of the larger algebra restrict to compatible characters on the section. If $`d_1=d\circ r+\chi\thinspace1`$ and the larger module is irreducible, then $`(\tau,d)`$ is irreducible.

**Proof.** Compact covariance follows from equivariance of the section. The differential condition is unchanged since the section preserves the compact Lie embedding, and the compact representation is the same. This also proves the assertions about characters. Any subspace stable under $`\tau`$ and $`d`$ is stable under $`d\circ r+\chi\thinspace1`$, proving irreducibility. $`\square`$
