---
id: unitary_shimura.split_variables
title: The complexification of the real split directions
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.positive_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitVariables
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.splitValue
  - Langlands.RealCoveringGroups.StandardIntegral.splitPull
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# The complexification of the real split directions

**Definition.** Write $`X`$ for the real span of the restricted roots and $`D=X^*\times X^*`$. For $`y=(y_1,y_2)\in D`$, $`\lambda\in X`$ and $`w`$ in the Weyl group put

$$
 \langle y,\lambda\rangle=y_1(\lambda)+\mathrm i y_2(\lambda),\qquad
 yw=(y_1\circ w,y_2\circ w).
$$
