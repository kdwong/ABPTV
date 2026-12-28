---
id: unitary_shimura.restricted_long
title: The head of a standard induction and the socle of the opposite induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_boundary
- unitary_shimura.chamber_stabilizer
- unitary_shimura.frame_long
- harish_chandra.intrinsic_image
- harish_chandra.opposite_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedLong
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.restricted_long
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The head of a standard induction and the socle of the opposite induction

**Theorem.** Fix opposite parabolics $`P,\bar P`$ with common Levi
$`M`$ and grading $`a`$. Use a Cartan chamber in each orientation.
Assume that the compact centralizer of $`a`$ is contained in the
compact Levi subgroup. Fix restricted Iwasawa coordinates for the
opposite minimal refinements, with $`A(x)=-a`$ for the grading $`x`$
of the second Cartan chamber. Let $`E`$ be an irreducible admissible
algebraic Levi module satisfying the ordinary tempered inequalities
for $`E^\vee`$ on the first refinement and $`E`$ on the second.
Take a compatible character $`\nu`$ with the normalized real character
equations of [[node:unitary_shimura.frame_long]], strictly positive
off the Levi. Put $`V=I_P(E,\nu)`$ and $`O=I_{\bar P}(E,\nu)`$.

The modules $`V,O,\mathrm{hd}V,\mathrm{soc}O`$ are
Harish-Chandra. For every proper submodule $`C`$ of $`V`$ one has
$`\mathrm{Hom}(C,O)=0`$. There exists a nonzero intertwiner
$`V\to O`$. For every such intertwiner $`T`$,

$$
 \ker T=\mathrm{rad}V,\qquad
 \mathrm{im}T=\mathrm{soc}O\simeq\mathrm{hd}V .
$$

The head and socle are irreducible. There is exactly one isomorphism
from the head to the socle giving $`T`$ after the canonical projection
and inclusion. Every intertwiner is uniquely a scalar multiple of $`T`$.

The opposite module $`O`$ is monoform. This means that $`O\ne0`$
and every nonzero morphism from a submodule of $`O`$ to $`O`$ is
injective.

**Proof.** The stabilizer lemma gives the geometric hypotheses for a
grading line. Vary the character along the Killing form of the
grading element. The fixed restricted coordinates supply a common
perturbation and all the opposite frames. The two chamber theorems
give the Harish-Chandra property, vanishing on every proper
submodule, and monoformness of $`O`$. The algebraic specialization
theorem supplies a nonzero operator. Apply the intrinsic image
theorem and closure of the Harish-Chandra category under quotients
and submodules. $`\square`$
