---
id: harish_chandra.weyl_induction_equiv
title: Conjugation of normalized induction by a compact representative
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inner_action
- harish_chandra.parabolic_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.WeylInductionEquiv
  declarations:
  - Langlands.HarishChandra.Parabolic.weyl_induction_equiv
---

# Conjugation of normalized induction by a compact representative

**Proposition.** Let $`A,B`$ be parabolics of a pair, and let $`k\in K`$ carry $`A`$ to $`B`$ by conjugation. Assume that conjugation induces the isomorphisms of compact Levi groups and parabolic Lie algebras and the compatible injection of the Levi quotients. If $`(F,\eta)`$ on $`A`$ identifies with the pullback of $`(E,\nu)`$ on $`B`$ by a linear isomorphism $`a:E\to F`$, then there is an isomorphism $`T:I_B(E,\nu)\to I_A(F,\eta)`$ satisfying

$$
\mathrm{ev}_A(Tv)=a(\mathrm{ev}_B(\pi_B(k)v)).
$$

**Proof.** Apply the transport theorem for normalized induction to the inner automorphism and its inverse. The half-traces agree under conjugation because the nilradicals are identified. Precompose the resulting isomorphism with the inner action on the module for $`B`$. The evaluation formula follows from the normalization in the transport theorem. $`\square`$
