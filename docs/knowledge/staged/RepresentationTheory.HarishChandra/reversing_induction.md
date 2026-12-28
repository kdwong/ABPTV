---
id: harish_chandra.reversing_induction
title: Opposite induction under reversal of the grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.reversing_character
- harish_chandra.reversing_compact_levi
- harish_chandra.reversing_parabolic
- harish_chandra.weyl_induction_equiv
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.ReversingInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.reversing_induction
---

# Opposite induction under reversal of the grading

**Proposition.** Let $`A,B`$ be opposite parabolics for $`a`$, with compact Levi the full stabilizer of $`a`$. Let $`k`$ reverse $`a`$ and let $`D:E\to F`$ be a linear isomorphism identifying the pullback of the inducing module $`E`$ by $`k`$ with $`F`$. If $`\nu`$ is an invariant character trivial on the compact Levi Lie algebra, then the pullback $`\eta`$ of $`\nu`$ is also such a character and

$$
I_B(E,\nu)\simeq I_A(F,\eta).
$$

The evaluations at the identity satisfy $`\mathrm{ev}_A(Tv)=D\mathrm{ev}_B(\pi_B(k)v)`$.

**Proof.** Use the induced automorphisms of the compact Levi and the Levi algebra, together with the parabolic isomorphism determined by the grading reversal. The pullback character satisfies the compact restrictions by the preceding lemma. The proposition on conjugation of normalized induction gives the isomorphism and evaluation formula. $`\square`$
