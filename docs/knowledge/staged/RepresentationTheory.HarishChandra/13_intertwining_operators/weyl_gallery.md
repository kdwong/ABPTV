---
id: unitary_shimura.weyl_gallery
title: An admissible length-additive factorization into single-wall steps
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.minimal_galleries
- unitary_shimura.weyl_inclusion
- unitary_shimura.wall_inversions
- unitary_shimura.weyl_chambers
- unitary_shimura.opposite_chambers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylGallery
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_gallery
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_longest_at_end
---

# An admissible length-additive factorization into single-wall steps

**Theorem.** Let $`s`$ be the initial chamber of a fixed standard
Levi and $`t`$ any relative chamber. Let $`n`$ be the number of walls
separating $`s`$ and $`t`$. There is a sequence $`Q_0,\dots,Q_n`$
of chambers from $`s`$ to $`t`$ and a length-additive factorization
$`u_0=1`$, $`u_{j+1}=v_j u_j`$ with $`u_j`$ the admissible representative
of $`Q_j`$. Each step crosses one new wall, and the inversion set of
$`v_j`$ consists precisely of the transported roots of that wall.
If $`t`$ is opposite to $`s`$, then $`u_n=w_Gw_J`$, where $`w_G`$ is the
longest Weyl element and $`w_J`$ the longest element in the stabilizer
of the inducing parameter.

**Proof.** Use a minimal gallery and the bijection from admissible
Weyl elements to relative chambers. The representative of the
initial chamber is the identity. Set $`v_j=u_{j+1}u_j^{-1}`$.
The order criterion proves length additivity. The formula for
the roots reversed at one wall identifies each inversion set.
The relative longest element is admissible and corresponds to
the opposite chamber, so uniqueness gives the last assertion.
$`\square`$
