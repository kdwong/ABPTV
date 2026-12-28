---
id: unitary_shimura.chamber_opposition
title: Levi opposition from the ambient Cartan decompositions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.levi_opposition
- unitary_shimura.levi_representative
- unitary_shimura.chamber_centre
- unitary_shimura.levi_spectra
- harish_chandra.spectral_exchange
- harish_chandra.opposition_half_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberOpposition
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.opposition
---

# Levi opposition from the ambient Cartan decompositions

**Theorem.** Let $`J`$ be the simple Levi roots and $`\xi`$ a
dominant parameter with zero simple set $`J`$. Assume the two
Cartan decompositions have opposite split directions and fit a
common restricted Iwasawa decomposition. Suppose the compact
Levi is the stabilizer of the parabolic grading. Write $`N,M`$
for the two minimal Levi radical generating sets, $`H_y`$ and
$`H'_y=-H_y`$ for the split directions, and $`\rho_M`$ for the
half trace on the first radical. There are a compact Levi
element $`k`$, a bijection $`D`$ of the real split directions,
and a permutation $`\pi`$ of $`J`$ such that

$$
 \mathrm{Ad}(k)H_y=H'_{D y},\qquad
 (D y)(\alpha_{\pi(i)})=y(\alpha_i),\qquad
 (D y)(\rho_M)=y(\rho_M).
$$

Moreover $`\mathrm{Ad}(k)`$ carries the span of $`N`$ onto
the span of $`M`$.

**Proof.** Let $`w`$ be the longest element of the stabilizer of
$`\xi`$ and choose the compact representative given above. Put
$`D y=-y\circ w`$. Then $`D`$ is involutive. The first two
identities follow from the representative formula and the
permutation of simple Levi roots by $`-w`$. Put
$`\delta(\alpha_i)=1`$ for each simple restricted root. Then
$`D\delta-\delta`$ vanishes on $`J`$, so that $`H_{D\delta}-H_\delta`$
is central in the Levi. Thus $`\mathrm{Ad}(k)`$ anticommutes
with $`\mathrm{ad}H_\delta`$ on the Levi and exchanges the
two spectral subspaces. The trace comparison on their direct
sum with the common centralizer gives the third identity.
$`\square`$
