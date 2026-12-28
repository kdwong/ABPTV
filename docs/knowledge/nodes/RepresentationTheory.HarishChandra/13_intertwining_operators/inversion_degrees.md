---
id: unitary_shimura.inversion_degrees
title: The compulsory and extra inverse powers in each root space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_half_sum
- unitary_shimura.cell_commutator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InversionDegrees
  declarations:
  - Langlands.RealCoveringGroups.Bruhat.inversion_degrees
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The compulsory and extra inverse powers in each root space

**Lemma.** Let $`S`$ be a finite index set and write $`r_j\alpha_j`$ for the root of the $`j`$-th inversion vector. Suppose $`\alpha_j>0`$, $`w^{-1}\alpha_j<0`$, and the sum of the integers $`r_j`$ with $`\alpha_j=\alpha`$ is the effective root multiplicity $`m_\alpha`$ on this inversion set and zero elsewhere. If $`k_j\ge0`$ are integers, there are nonnegative integers $`b_\alpha`$ supported on the positive roots such that

$$
 \sum_j (1+k_j)r_j\ell(\alpha_j)
 =\ell(d_w)+\sum_\alpha b_\alpha\ell(\alpha),\qquad
 d_w=\sum_{\alpha>0,\thickspace w^{-1}\alpha<0}m_\alpha\alpha.
$$

**Proof.** Split off one copy of each inverse power. Group these first copies by the indivisible root to obtain $`\ell(d_w)`$. The remaining coefficient of $`\alpha`$ is $`\sum_{\alpha_j=\alpha}k_j r_j`$. $`\square`$
