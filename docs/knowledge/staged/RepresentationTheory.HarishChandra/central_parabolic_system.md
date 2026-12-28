---
id: harish_chandra.central_parabolic_system
title: A common central character on all normalized inductions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_parameter_family
- harish_chandra.central_family
- harish_chandra.central_system
- harish_chandra.central_generation
- harish_chandra.central_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CentralParabolicSystem
  declarations:
  - Langlands.HarishChandra.Parabolic.central_parabolic_system
---

# A common central character on all normalized inductions

**Theorem.** Consider a family of parabolic projections as in the central parameter family proposition. Suppose that the smaller inductions admit a simultaneously normalized rational system on a common compact representation, are Harish-Chandra modules at $`o`$, and that the extreme map has greatest proper kernel, least nonzero image and spans the full intertwining space. For any enlarged inducing action $`d_1=dm+\chi\thinspace1`$ and any character $`\nu_1`$ with $`\mu_o=\nu_1 n`$, the enlarged normalized inductions admit such a system at $`\nu_1`$. The compact evaluation maps are unchanged.

**Proof.** Apply the central parameter family proposition. In each chamber add the same scalar $`c`$ to the action pulled back by the projection of ambient algebras. The evaluation equation for normalized induction holds by the pullback formula and equality of the radical traces. The linear maps of the original rational family remain intertwining operators. Conversely surjectivity of the projection recovers the original intertwining equations by subtraction of the common scalar. The same argument recovers the invariant subspaces. Finite generation is preserved and the compact group has not changed. These observations give all the assertions. $`\square`$
