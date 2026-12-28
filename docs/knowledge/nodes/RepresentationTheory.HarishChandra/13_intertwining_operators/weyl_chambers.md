---
id: unitary_shimura.weyl_chambers
title: The parameter chambers and the Weyl elements carrying a standard Levi to a standard Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.levi_signs
- unitary_shimura.simple_levi_transport
- unitary_shimura.weyl_signs
- unitary_shimura.dominant_shortest
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylChambers
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_of_chamber
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_unique
  - Langlands.RealCoveringGroups.StandardIntegral.weylChambers
  - Langlands.RealCoveringGroups.StandardIntegral.weylChambers_spec
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The parameter chambers and the Weyl elements carrying a standard Levi to a standard Levi

For a parabolically positive parameter $`\xi`$ there is a
bijection between $`\lbrace w:wJ\subset\Delta\rbrace`$ and the chambers
of the relative walls. In this bijection the separating walls
are precisely the distinct forms of roots inverted by $`w`$.

**Proof.** The theorem on Weyl signs gives one chamber for
each such element. Conversely take $`y`$ in the desired chamber.
A shortest Weyl element taking $`y`$ into the closed dominant
chamber inverts the positive roots with negative evaluation
and sends the simple roots with zero evaluation to simple roots.
In particular it transports $`J`$ to simple roots. Thus it gives
the required chamber. The chamber determines the signs outside
the Levi, and the signs of positive Levi roots remain positive.
All positive-root signs determine the Weyl element. $`\square`$
