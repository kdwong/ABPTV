---
id: unitary_shimura.ordinary_slope_orbit
title: Recurring ordinary slopes are restricted Weyl translates
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_orbit_reflection
- harish_chandra.recurring_slope
- harish_chandra.recurring_reflection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.OrdinarySlopeOrbit
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.ordinary_slope_orbit
---

# Recurring ordinary slopes are restricted Weyl translates

**Theorem.** Assume the hypotheses for the finite affine list of ordinary weights. Suppose the minimal parabolics at the simple restricted walls realize the corresponding reflections, the complex and restricted coroot projections are compatible, and the inducing slope restricts to the dominant restricted weight $`\zeta`$. If the ordinary weight $`c+zf`$ occurs for uncountably many parameters, then $`f=v\zeta`$ on the split coordinates for some restricted Weyl element $`v`$.

**Proof.** Consider all slopes with this property, allowing any intercept. The reflection lemma makes this set stable under the simple restricted reflections. The recurring slope proposition identifies each member with a complex Weyl translate annihilating compact directions. The grading functional vanishes on compact directions by the hypotheses on the inducing line. Apply the restricted orbit theorem for a reflection-stable collection. $`\square`$
