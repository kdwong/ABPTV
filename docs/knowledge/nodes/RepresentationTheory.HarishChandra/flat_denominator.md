---
id: harish_chandra.flat_denominator
title: Constancy in a principal neighbourhood of the identity
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.uniform_denominator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.FlatDenominator
  declarations:
  - Langlands.HarishChandra.Orbit.flat_denominator
  - Langlands.HarishChandra.Orbit.identity_denominator
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Constancy in a principal neighbourhood of the identity

**Proposition.** Let $`A`$ be a Noetherian commutative complex algebra with augmentation $`\epsilon`$, and let finitely many derivations $`D_i`$ have values at the augmentation separating $`m/m^2`$ for $`m=\ker\epsilon`$. For $`a\in m`$ with $`D_i(a)=0`$ for all $`i`$, there is $`t\in A`$ such that $`\epsilon(t)=1`$ and $`ta=0`$. This holds for the coordinate algebra of an affine group with finite-dimensional Lie algebra if every left-invariant derivation kills $`a`$.

**Proof.** Apply the uniform neighbourhood proposition to the two-element set $`\lbrace0,a\rbrace`$, which is stable under the given derivations and vanishes at the distinguished point. $`\square`$
