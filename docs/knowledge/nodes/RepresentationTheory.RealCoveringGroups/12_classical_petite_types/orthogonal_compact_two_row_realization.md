---
id: unitary_shimura.orthogonal_compact_two_row_realization
title: Compact realization of the inflated two-row classes in orthogonal coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_type_a_normalizer_projection
- unitary_shimura.orthogonal_negative_factor_level
- unitary_shimura.exterior_tensor_orbit_spherical
- unitary_shimura.exterior_tensor_rotation_level
- unitary_shimura.spherical_petite_realization
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactWeylRealization
  declarations:
  - Langlands.RealCoveringGroups.exists_orthogonalCompactInflatedTwoRowRealization
verification:
  alignment: pending
---

# Compact realization of the inflated two-row classes in orthogonal coordinates

Let $`J`$ and $`U`$ be finite coordinate sets with $`J`$ nonempty,
put $`n=|J|`$, and let $`N`$ be the stabilizer of the shared split
diagonal directions in $`K=\mathrm{SO}(J\sqcup U)\times \mathrm{SO}(J)`$. Let $`M`$ be the kernel of the signed
coordinate action of $`N`$. The unsigned action is the homomorphism
$`N/M\to S_J`$ obtained by retaining the permutation of the shared
coordinates. For $`1\le r\le n`$, subset deletion sends a complex
function $`f`$ on $`r`$-element subsets to the function
$`(D_r f)(T)=\sum_{S\supset T}f(S)`$ on $`(r-1)`$-element subsets.

**Proposition.** For each $`r`$ with $`1\le r`$ and $`2r\le n`$, inflate
the two-row representation $`\ker D_r`$ from $`S_J`$ to $`N/M`$ by the
unsigned action. For every family of tangents of standard paired
or doubled rotations, taken with either overall sign, this inflated
representation embeds in $`\mathrm{Hom}_M(\tau,\mathbb C)`$
for some smooth irreducible representation $`\tau`$ of $`K`$ of level
at most two. This applies in particular to the standard odd and
equal orthogonal products.

**Proof.** Choose $`r`$ disjoint pairs of elements of $`J`$. Take the
wedge $`w`$ of the isotropic vectors $`e_a+i e_b`$ on these pairs, and
let $`L`$ be the span of the $`\mathrm{SO}(J)`$-orbit of $`w\otimes w`$.
The coordinate-plane weight bound gives level at most two for $`L`$.
Pulling $`L`$ back along the negative factor projection preserves
that bound for the given family. The type $`A`$ normalizer
calculation identifies the full spherical multiplicity of $`L`$
with $`\ker D_r`$. The quotient projection to the type $`A`$ normalizer
quotient is the unsigned action, and the compact Cartan kernel
maps onto the type $`A`$ kernel. Thus the spherical multiplicity
of the pullback is the inflation of $`\ker D_r`$. The unsigned
action is surjective, so this inflation is irreducible. The
compact summand comparison gives a smooth irreducible summand
of level at most two in whose spherical multiplicity the inflated
class embeds. $`\square`$
