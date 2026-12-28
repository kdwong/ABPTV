---
id: harish_chandra.opposite_hermitian_duality
title: Hermitian duality with the opposite induced module
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.reversing_induction
- harish_chandra.induced_hermitian_duality
- harish_chandra.hermitian_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.OppositeHermitianDuality
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.hermitian_duality
---

# Hermitian duality with the opposite induced module

**Theorem.** Let $`A,B`$ be opposite parabolics for a grading $`a`$, with compact Levi the full stabilizer. Assume the real compact decomposition, reality of the half-trace and reductivity hypotheses of the induced Hermitian duality theorem for $`A`$. Let $`E`$ be admissible and $`F`$ in Hermitian duality with $`E`$. Suppose $`k`$ reverses the grading, the pullback of $`E`$ by $`k`$ is isomorphic to $`F`$ and the pullback of $`\nu`$ agrees with $`-\overline{\nu}`$ on the real Levi directions. Then $`I_B(E,\nu)`$ is in Hermitian duality with $`I_A(E,\nu)`$.

**Proof.** The isomorphism for a grading reversal identifies $`I_B(E,\nu)`$ with $`I_A(F,\eta)`$ at the pullback parameter $`\eta`$. By the hypothesis on real Levi directions, $`\overline{\eta(rX)}=-\nu(rX)`$ for every real parabolic direction $`X`$. Apply the induced Hermitian duality theorem and pull back the resulting pairing. $`\square`$
