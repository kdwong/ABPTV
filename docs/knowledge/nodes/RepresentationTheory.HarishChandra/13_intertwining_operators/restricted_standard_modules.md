---
id: unitary_shimura.restricted_standard_modules
title: The Langlands quotient and compatible Weyl products in the compact realization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_grading_line
- unitary_shimura.restricted_boundary
- unitary_shimura.chamber_stabilizer
- unitary_shimura.frame_standard_modules
- harish_chandra.head_range
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.RestrictedStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.restricted_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Langlands quotient and compatible Weyl products in the compact realization

**Theorem.** Fix the two Cartan chambers and restricted Iwasawa
coordinates of the long image theorem. Let $`E`$ be irreducible
admissible and suppose $`E`$ and $`E^\vee`$ satisfy the indicated
ordinary tempered inequalities. Use an affine family of compatible
characters $`\nu_z`$ with strictly positive normalized real parameter
$`\xi`$ at $`o`$. Let $`w`$ lift $`\xi`$, with
$`\nu_w-\nu_0=\kappa(a,-)|_{\mathfrak m}`$, and use the normalized
complex wall forms restricting to the relative coroot forms.
Assume the parabolic splittings, opposite parabolics and adjacent
inductions in stages of [[node:unitary_shimura.frame_standard_modules]],
and the compact centralizer condition for $`a`$.

The compact realizations admit a simultaneous rational normalization
with regular nonzero values on increasing chamber intervals.
Every admissible length-additive Weyl factorization gives the
corresponding exact composition of operators. For the long value $`T`$
from the initial module $`V`$ to the opposite module $`O`$, the kernel
is the greatest proper submodule, equal to the radical. The image
is the least nonzero submodule, equal to the socle. Its induced isomorphism
$`\mathrm{hd}V\to\mathrm{soc}O`$ is unique over $`T`$,
and these modules are irreducible Harish-Chandra modules. Every
intertwiner from $`V`$ to $`O`$ is uniquely a scalar multiple of $`T`$.
Every surjection $`p:V\to E'`$ onto an irreducible simultaneous
module factors $`T`$ through a unique isomorphism $`E'\to\mathrm{im}T`$.

**Proof.** The fixed Iwasawa coordinates supply both perturbations
and the opposite frames. The stabilizer lemma and the slope identity
give the grading line, since restriction of the family to
$`\mathbb Cw`$ is affine. Apply the simultaneous factorization theorem
for frames. Its greatest proper kernel and least nonzero image
identify the simple head and the socle by the canonical projection
and inclusion. The head is Harish-Chandra by closure under quotients,
and the socle is the Harish-Chandra image of $`T`$. Every maximal
proper kernel equals the greatest proper submodule, giving the
last isomorphism. $`\square`$
