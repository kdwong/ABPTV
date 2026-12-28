---
id: unitary_shimura.restricted_boundary
title: Fixed restricted coordinates at a singular grading
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_interior
- unitary_shimura.restricted_frame
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedBoundary
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.RestrictedIwasawa.boundary
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Fixed restricted coordinates at a singular grading

**Proposition.** Let the nonnegative chamber element $`x`$ correspond
to $`-a`$ under $`A`$, and let $`i`$ have image
$`\mathrm{span}\bar N`$. There exists $`b`$ such that $`-b`$ and $`b`$
are the interior perturbations of $`-a`$ and $`a`$ on $`N`$ and
$`\bar N`$, respectively, and that for every $`t>0`$ there is an
opposite frame for $`N,i,-a-tb`$.

**Proof.** Choose $`y`$ taking value one on every simple root.
Set $`b=-A(y)`$. The two perturbations and all the asserted
frames follow from the restricted chamber construction. $`\square`$
