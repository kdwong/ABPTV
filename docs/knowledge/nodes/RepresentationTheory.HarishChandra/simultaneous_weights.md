---
id: harish_chandra.simultaneous_weights
title: Finiteness of the split weights for a common central action
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.product_action
- harish_chandra.trace_naturality
- harish_chandra.refined_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.SimultaneousWeights
  declarations:
  - Langlands.HarishChandra.Osborne.IsRefinement.simultaneous_weights
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finiteness of the split weights for a common central action

**Theorem.** Suppose $`\mathfrak g`$ is finite dimensional. Retain the hypotheses on $`\Delta,H,S,j`$ and the matrix $`A`$ of the refined polynomial proposition. For each $`r\in R`$, let $`\sigma_r`$ be a representation and $`v_r\ne0`$ a vector killed by $`S`$ with $`\sigma_r(H)v_r=\eta_r v_r`$ and $`\sigma_r(\Delta)v_r=\chi_r v_r`$. Suppose for each $`d>0`$ there is a scalar $`a_d`$ independent of $`r`$ such that $`\mathrm{tr}(\sigma_r(A)^d)v_r=a_d v_r`$. Then the set of $`\eta_r`$ is finite.

**Proof.** On the product representation define $`D`$ to act in coordinate $`r`$ by $`\sigma_r(\Delta)-\chi_r`$. Then $`D`$ kills $`v=(v_r)_r`$ and its commutator with the Lie action agrees with that of $`\Delta`$. The trace condition holds on $`v`$. The refined polynomial proposition gives a nonzero $`p`$ with $`p(\sigma(H))v=0`$. Projecting to each coordinate gives $`p(\eta_r)v_r=0`$ and hence $`p(\eta_r)=0`$. $`\square`$
