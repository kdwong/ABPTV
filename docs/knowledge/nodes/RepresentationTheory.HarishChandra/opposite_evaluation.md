---
id: harish_chandra.opposite_evaluation
title: Formal evaluation for the opposite parabolic
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.radical_compact
- harish_chandra.radical_levi
- harish_chandra.jet_frame
- harish_chandra.formal_hom
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.OppositeEvaluation
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.opposite_evaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Formal evaluation for the opposite parabolic

Let $`\sigma_z`$ be the infinitesimal actions in the compact
realization of normalized induction. Assume evaluation $`q`$ is
nonzero, the splittings are opposite, and the character direction
is regular.

**Theorem.** There is a sequence of compact Levi equivariant maps
$`F_n:V\to E`$ beginning with $`F_0=q`$ which is a formal morphism
from $`\sigma_z`$ restricted to the opposite parabolic to the
normalized inducing action there.

**Proof.** Choose dual families for the nondegenerate first
derivative form. Take the formal solution of the nilradical
equations for precomposition. Compact equivariance is already
proved. For an element of the radical both target actions vanish,
so the coefficient equation is precisely the nilradical equation.
For an element of the Levi use the formal Levi identity. These
subspaces span the opposite parabolic. The leading equation follows
from the two restrictions of the direction. $`\square`$
