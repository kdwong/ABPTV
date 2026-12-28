---
id: unitary_shimura.split_slope_maximum
title: Dominant translate in a family of split slopes
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.SplitSlopeMaximum
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.split_slope_maximum
---

# Dominant translate in a family of split slopes

**Lemma.** Let $`Q`$ be a set of complex-valued functions of the complexified split coordinates, closed under precomposition with each simple restricted reflection. Suppose that each function in $`Q`$ is additive on the real directions. For $`f\in Q`$, some restricted Weyl translate $`f'`$ lies in $`Q`$ and has nonnegative real part on every simple restricted coroot.

**Proof.** Let $`H`$ take value one on every simple root. Maximize $`\mathrm{Re}\thinspace f'(H)`$ on the finite set of translates in $`Q`$. The simple reflection $`s_i`$ carries $`H`$ to $`H-\alpha_i^\vee`$. Comparing with the translate by $`s_i`$ and applying additivity gives $`\mathrm{Re}f'(\alpha_i^\vee)\ge0`$. $`\square`$
