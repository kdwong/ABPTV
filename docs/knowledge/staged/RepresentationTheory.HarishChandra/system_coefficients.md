---
id: harish_chandra.system_coefficients
title: Scalar normalization by one nonzero coefficient of the long operator
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.system_rescaling
- harish_chandra.standard_system
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SystemCoefficients
  declarations:
  - Langlands.HarishChandra.IsStandardSystem.coefficient_normalization
  - Langlands.HarishChandra.IsStandardSystem.coherent_iff
---

# Scalar normalization by one nonzero coefficient of the long operator

**Proposition.** Suppose that $`s`$ is an initial chamber, $`t`$ is a final chamber and $`D`$ is a standard system for the specified family. Let $`B_{ij}`$ be arbitrary nonzero regular choices for $`i\le j`$. Fix $`v,f`$ with $`f(B_{st}v)\ne0`$. Put

$$
 m_j=f(B_{jt}B_{sj}v),\qquad n_{ij}=f(B_{jt}B_{ij}B_{si}v).
$$

All these coefficients are nonzero for $`i\le j`$. The operators $`(m_j/n_{ij}) B_{ij}`$ form a standard system. For each increasing interval the resulting operator is independent of the detecting vector and functional. Moreover $`B`$ itself is coherent if and only if $`m_j=n_{ij}`$ on every increasing interval.

**Proof.** Write $`B_{ij}=b_{ij}D_{ij}`$ by regularity, with $`b_{ij}\ne0`$. Coherence of $`D`$ gives $`m_j=b_{jt}b_{sj}f(D_{st}v)`$ and $`n_{ij}=b_{jt}b_{ij}b_{si}f(D_{st}v)`$. These quantities are nonzero. The corrected map is $`(b_{sj}/b_{si})D_{ij}`$, so the rescaling lemma applies and gives the claimed independence. If the two coefficients agree the correction is the identity. Conversely the product formula on $`(s,i,j)`$ implies equality of the two coefficients. $`\square`$
