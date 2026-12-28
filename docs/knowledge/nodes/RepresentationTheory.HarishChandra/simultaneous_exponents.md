---
id: harish_chandra.simultaneous_exponents
title: The ordinary exponents of a family with common trace scalars
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.refined_eigenform
- harish_chandra.simultaneous_weights
- harish_chandra.trace_naturality
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.SimultaneousExponents
  declarations:
  - Langlands.HarishChandra.Osborne.IsRefinement.simultaneous_exponents
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The ordinary exponents of a family with common trace scalars

**Theorem.** Assume the refinement and matrix conditions of the theorem on simultaneous weights. Let $`(V_r)`$ be a family of Lie modules with finite-dimensional first coinvariants by $`i(\mathfrak u)`$. Suppose each $`\mathrm{tr}(\sigma_r(A)^d)`$, $`d>0`$, acts by a scalar independent of $`r`$. For any choice of ordinary exponent $`\eta_r`$ of $`H`$ on each $`V_r`$, the set $`\lbrace\eta_r\rbrace`$ is finite.

**Proof.** Refine the ordinary forms to eigenforms for $`\Delta`$ annihilated by $`S`$. Pass to the full dual of each $`V_r`$ and apply the theorem on simultaneous weights to $`-A^t`$. Its traces act by the prescribed scalars by the duality formula. The weights for the dual action of $`H`$ are $`-\eta_r`$. Taking negatives gives the assertion. $`\square`$
