---
id: harish_chandra.formal_lift
title: Compact Frobenius reciprocity for formal morphisms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.formal_hom
- harish_chandra.compact_defect
- harish_chandra.compact_pairing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FormalLift
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.formal_lift
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact Frobenius reciprocity for formal morphisms

Let the actions $`\delta_z`$ on $`W`$ give a common compact realization
of induction, with evaluation $`q`$. Let the source be an affine
family of compatible differential actions $`\sigma_z`$ on $`V`$.

**Proposition.** Every formal morphism $`F`$ on restriction to the
inducing parabolic, with target the normalized inducing module,
lifts to a formal morphism $`T`$ with target $`W`$ and $`q T_n=F_n`$.

**Proof.** Compact Frobenius reciprocity gives compact equivariant
maps $`T_n`$ with the required evaluations. The difference between
the two sides in each formal equation is additive in the Lie
algebra argument and transforms by compact covariance. It vanishes
on the compact algebra by differentiation. At a parabolic element
its evaluation is zero by the corresponding equation for $`F`$.
Separation by compact translates gives the full equation. $`\square`$
