---
id: harish_chandra.inverse_parabolic
title: A parabolic inverse image with a fixed Levi
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_stage
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.InverseParabolic
  declarations:
  - Langlands.HarishChandra.Parabolic.IsInverseParabolic
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A parabolic inverse image with a fixed Levi

**Definition.** Let $`Q`$ be a parabolic in $`G`$ with Levi $`L`$, and let $`B`$ be a parabolic in $`L`$ with Levi $`M`$. For a parabolic $`U`$ in $`G`$ with Levi $`M`$ write $`j`$ and $`r`$ for the inclusions and Levi projections, with the parabolic as subscript. We say that $`U`$ is the inverse image of $`B`$ if the compact Levi inclusion is the composite, and if there are Lie homomorphisms $`c:\mathfrak u\to\mathfrak q`$ and $`s:\mathfrak u\to\mathfrak b`$ satisfying

$$
j_U=j_Qc,\qquad r_U=r_Bs,\qquad r_Q c=j_B s,\qquad
c(\mathfrak u)=r_Q^{-1}(j_B(\mathfrak b)).
$$

These equalities concern the two inclusions of parabolic Lie algebras and their Levi projections. No choice of inducing character occurs.
