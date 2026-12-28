---
id: unitary_shimura.tempered_standard_system
title: Rational intertwining operators for a single tempered inducing module
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_standard_modules
- unitary_shimura.induction_at_walls
- unitary_shimura.chamber_opposition
- unitary_shimura.chamber_half_sums
- unitary_shimura.inducing_family
- unitary_shimura.chamber_grading_line
- harish_chandra.generic_region
- unitary_shimura.unitary_tempered
- harish_chandra.standard_system
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.TemperedStandardSystem
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.tempered_standard_system
---

# Rational intertwining operators for a single tempered inducing module

**Theorem.** Let a proper parabolic and its opposite be the
extreme chambers among the parabolics with a common Levi. Use
compatible Cartan and Iwasawa decompositions with opposite split
coordinates and a real compact Levi Zariski dense in the algebraic
compact Levi. Let the Levi be the centralizer of its grading.
Suppose the parabolics on either side of each wall are the
inverse images of opposite parabolics of the wall Levi.
Write $`X_J`$ for the annihilator of the simple Levi coroots and
$`\Omega=\mathbb C\otimes_{\mathbb R}X_J`$. Let $`E`$ be an arbitrary
irreducible unitarizable Harish-Chandra module of the Levi
satisfying the normalized tempered criterion for its minimal radical.
Let $`\nu`$ be a compact-invariant character trivial on the compact
algebra, with real part the Killing weight $`\xi`$ of the grading.

Put $`o=1\otimes\xi`$. For the family of characters

$$
  \nu_z(Y)=\nu(Y)+\kappa(J_{P,\mathbb C}(z-o),Y)
$$

there is a simultaneous rational normalization of the intertwining
operators in the common compact realization. It is regular and nonzero
at $`o`$ on every increasing interval. The values compose on nested
intervals, and each spans the corresponding line of regular values.
All the intermediate inductions are Harish-Chandra modules.
Every chamber is irreducible away from at most countably many
parameters on each complex line parallel to $`o`$.
At each increasing adjacency there are evaluations in stages
$`r,q`$ and a unique nonzero regular opposite operator $`S`$ in the
wall Levi such that $`qT_{ij}=Sr`$. The operator between the extreme chambers has greatest proper kernel,
least nonzero image and spans the entire space of intertwiners between
them.

**Proof.** The split centre theorem supplies the complex family of
inducing directions, and $`J_{P,\mathbb C}(o)=a`$. Translate the
character by the opposite of this direction. The translated
character is purely imaginary on real split directions. The
half-trace identities give both normalized shifts. Unitarity gives
the tempered criterion on the contragredient. The opposition theorem
constructs the representative of the longest Levi element and
proves the half-trace identity. This representative transports
the original criterion
to the opposite minimal radical. Apply the split standard module
theorem with this family and the two extreme chambers. The character
at $`o`$ is $`\nu`$ by linearity. Each normalized wall coordinate
has value one at $`o`$. Restriction to the line through $`o`$ gives
the grading line, so the generic simplicity theorem applies at
each chamber with its opposite. Apply the induction theorem at the walls to
the resulting normalized system and the given decompositions in
stages. $`\square`$
