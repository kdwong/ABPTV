---
id: unitary_shimura.relative_walls
title: Distinct walls on the space of parabolic characters
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_levi_chamber
- unitary_shimura.positive_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RelativeWalls
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.relativeForm
  - Langlands.RealCoveringGroups.StandardIntegral.relativeWalls
  - Langlands.RealCoveringGroups.StandardIntegral.mem_relativeWalls
  - Langlands.RealCoveringGroups.StandardIntegral.relative_wall_one
  - Langlands.RealCoveringGroups.StandardIntegral.relative_wall_sign
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Distinct walls on the space of parabolic characters

Take $`\xi`$ in the split parameter space $`X_J`$ of the Levi.
For each root $`\alpha`$ with $`\langle\xi,\alpha^\vee\rangle>0`$
use the form

$$
 h_\alpha(y)=\frac{\langle y,\alpha^\vee\rangle}
                  {\langle\xi,\alpha^\vee\rangle}
 \quad (y\in X_J).
$$

The set of these forms is finite and every member takes value
one on $`\xi`$. The sign of each form at $`y`$ is the sign of the
coroot pairing at $`y`$.

**Proof.** The forms are the image of a subset of a finite root
system. The denominator in the formula is strictly positive.
The assertions follow by division. $`\square`$
