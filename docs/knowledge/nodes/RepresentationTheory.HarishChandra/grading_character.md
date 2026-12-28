---
id: harish_chandra.grading_character
title: An affine family of Levi characters through a given parameter
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.grading_line
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingCharacter
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.exists_grading_line
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An affine family of Levi characters through a given parameter

**Proposition.** Let $`P,\bar P`$ be opposite parabolics of a symmetric pair, with common Levi pair $`(\mathfrak l,H)`$, positive grading $`a`$, and invariant Levi character $`\nu`$ vanishing on $`\mathfrak h`$. Write $`\kappa`$ for the Killing form. Suppose $`\kappa(a,\mathfrak k)=0`$ and the compact stabilizer of $`\kappa(a,-)`$ is $`H`$. There exists a grading line of invariant Levi characters vanishing on $`\mathfrak h`$ with value $`\nu`$ at zero.

**Proof.** Put $`\nu_z(Y)=\nu(Y)+z\kappa(a,Y)`$. The second term vanishes on brackets since $`\kappa(a,[X,Y])=\kappa([a,X],Y)=0`$ on the Levi. Invariance under $`H`$ follows from invariance of the Killing form under automorphisms and the fact that $`H`$ fixes $`a`$. Vanishing on $`\mathfrak h`$ follows from the inclusion in $`\mathfrak k`$. $`\square`$
