---
id: harish_chandra.half_sum_conjugation
title: Transport of the trace weight of a nilradical
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.nilradical_half_sum
- harish_chandra.pair_conjugation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.HalfSumConjugation
  declarations:
  - Langlands.HarishChandra.Parabolic.IsNilradicalHalfSum.transport
---

# Transport of the trace weight of a nilradical

**Lemma.** Let $`\rho\in X`$ represent the half trace for a spanning
set $`N`$ of a nilradical and split directions $`Z_y`$, $`y\in X^*`$.
Let $`k`$ belong to the compact Levi group, and suppose that
$`\mathrm{Ad}(k)\langle N\rangle=\langle M\rangle`$ and
$`\mathrm{Ad}(k) Z_y=Z'_{D y}`$, where $`D`$ is a surjection
of $`X^*`$ preserving evaluation at $`\rho`$. Then $`\rho`$ represents
the half trace for $`M`$ and $`Z'`$.

**Proof.** Every new direction has the form $`Z'_{D y}`$.
The restriction of $`\mathrm{Ad}(k)`$ to $`\langle N\rangle`$
conjugates the old adjoint action to the new one on $`\langle M\rangle`$.
Conjugation preserves the trace, and $`(D y)(\rho)=y(\rho)`$. $`\square`$
