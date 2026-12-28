---
id: harish_chandra.affine_factors
title: Products of affine factors with multiplicities
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parameter_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineFactors
  declarations:
  - Langlands.HarishChandra.Jacquet.affineFactors
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Products of affine factors with multiplicities

**Definition.** For complex scalars $`a_i,b_i`$ indexed by $`I`$ and a finite list $`L`$ in $`I`$, write $`P_L(z,X)=\prod_{i\in L}(X-(a_i+zb_i))`$. Products are taken with repetitions. The empty list gives the constant polynomial one.
