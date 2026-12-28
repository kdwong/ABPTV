---
id: unitary_shimura.real_standard_system
title: The standard intertwining system from the two opposite parabolics
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.metric_presentation
- unitary_shimura.opposite_presentation
- unitary_shimura.presentation_chamber
- unitary_shimura.cartan_arrangement
- unitary_shimura.regrade_cartan
- unitary_shimura.tempered_standard_system
- unitary_shimura.restricted_iwasawa_of_involution
- harish_chandra.graded_comparison
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.RealStandardSystem
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.real_standard_system
---

# The standard intertwining system from the two opposite parabolics

**Theorem.** Fix opposite parabolic splittings graded by $`a`$ and
$`-a`$, with one Cartan presentation for the initial parabolic.
Assume the real form, involution and interior positivity hypotheses
of [[node:unitary_shimura.presentation_chamber|the Cartan chamber theorem]].
The real directions of the
Levi split subspace and a spanning family of its minimal
nilradical come from the given real Levi algebra.
Assume the algebraic compact Levi is the stabilizer of the
grading, and the given real compact Levi subgroup is contained
in the ambient compact real form and Zariski dense in the
algebraic compact Levi. Let $`E`$ be an
irreducible unitarizable Harish-Chandra module of their common Levi
satisfying the tempered exponent inequalities. Let $`\nu`$ be a character
trivial on the compact Lie algebra, invariant under the compact Levi,
whose real part vanishes on the simple Levi coroots and is strictly
positive on each other simple coroot. The grading of the given
opposite pair may be any point in the corresponding open face.
There are parabolics for
all relative chambers, with all their opposite parabolics, and a
rational system of operators in the compact realization for the
Killing form variation through $`\nu`$. Every adjacent operator
is induced from the corresponding larger Levi. Each end realization
satisfies the compact evaluation law for the given parabolic.
The long Hom space is a line. The kernel and image of its
distinguished generator are the largest proper submodule and
the smallest nonzero submodule, respectively.

**Proof.** Use the metric presentation for the real inducing weight.
The grading dual to this weight has the original compact stabilizer
and determines the same pair of parabolics. The opposite presentation theorem supplies the
Cartan presentation and the interior positivity assertion in
the second orientation. Construct the minimal walls and their common
initial half trace in each orientation by the Cartan chamber
theorem. The second real split map is the negative of the first,
so the same involution and compact reality conditions apply.
The involution criterion supplies the restricted Iwasawa
decomposition. The chamber family theorem constructs all larger
Levi pairs and forms the parabolics by the positive eigenspaces of
the real grading in each chamber. The comparison for equal
gradings preserves the minimal refinements and their inducing
directions. The nilradical half sum is uniquely determined by the
positive radical. Apply the tempered standard system theorem to
the resulting family. The comparison also preserves the half trace
and Levi projection, so the two end evaluation laws hold for
the original presentations. Independence of opposition in the open
face recovers the initial grading of the two end chambers. $`\square`$
