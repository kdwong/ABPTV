---
id: harish_chandra.compact_conjugation
title: The evaluation formula for a conjugate parabolic
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.conjugate_parabolic
- harish_chandra.is_compact_family
- harish_chandra.finite_averages
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactConjugation
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.conjugate
---

# The evaluation formula for a conjugate parabolic

**Theorem.** Let $`(V,\rho,\sigma_z,q)`$ be a compact realization of normalized induction for a parabolic $`P`$ with the specified abstract Levi actions and characters. For any $`k\in K`$ the same actions on $`V`$ realize induction for $`kPk^{-1}`$ with evaluation $`q_k=q\rho(k^{-1})`$.

**Proof.** The relation $`k^{-1}(khk^{-1})=hk^{-1}`$ proves covariance with respect to the conjugate compact Levi. The relation $`\rho(k^{-1})\sigma_z(\mathrm{Ad}(k)X)=\sigma_z(X)\rho(k^{-1})`$ proves infinitesimal covariance, since the abstract Levi projection is unchanged. Separation follows from bijectivity of left translation. For a section $`f`$ of the conjugate parabolic, $`x\mapsto f(kx)`$ is a section of the original parabolic. Indeed it satisfies the transformation law, has values in the same finite-dimensional subspace and is regular by regularity of left translation. Apply fullness to that section. $`\square`$
