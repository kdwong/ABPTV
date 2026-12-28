---
id: unitary_shimura.chamber_trace
title: The minimal half sum in one orientation
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.radical_trace_sum
- unitary_shimura.normalized_minimal_trace
- unitary_shimura.chamber_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberTrace
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.half_trace
---

# The minimal half sum in one orientation

**Proposition.** Fix a Cartan chamber for $`P=LN`$ and an
opposite parabolic with common Levi $`L`$. Let $`H_y`$ denote the real split direction
indexed by $`y`$, and let $`\rho_M`$ be the half sum for the minimal
nilradical of the inducing Levi. Write $`r`$ for the half trace on the
full minimal nilradical. Then, for every $`y`$,

$$
 r(y,0)=\rho_P(H_y)+y(\rho_M).
$$

**Proof.** If the base is empty then $`y=0`$ by the simple root basis theorem, $`H_0=0`$ by linearity, and both sides vanish by the convention in rank zero. Otherwise choose a simple root. The source parabolic for its minimal
wall has the prescribed minimal nilradical and split direction.
Its Levi projection realizes $`r`$ as the half trace on that
nilradical. By the preceding decomposition of the half trace,
the two contributions are the half trace on the radical of $`P`$
and the half trace on the minimal Levi nilradical. The latter
is $`y(\rho_M)`$ by definition. $`\square`$
