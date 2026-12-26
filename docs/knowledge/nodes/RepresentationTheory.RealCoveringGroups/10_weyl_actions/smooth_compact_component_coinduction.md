---
id: unitary_shimura.smooth_compact_component_coinduction
title: Smoothness and level under compact coinduction
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_component_coinduction
- unitary_shimura.compact_multiplicity_summands
- unitary_shimura.compact_type_level
- unitary_shimura.periodic_compact_spectrum
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactComponentCoinduction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentSphericalPetite
  declarations:
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_coind_of_open_normal
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_coind_of_signed_rotations
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_of_injective_intertwining
  - Langlands.RealCoveringGroups.exists_smooth_bounded_sphericalMultiplicity_summand_of_pullback
  - Langlands.RealCoveringGroups.exists_sphericalPetiteCoinduced_summand_of_irreducible
verification:
  alignment: pending
---

# Smoothness and level under compact coinduction

Let $`K`$ be a real Lie group, let $`H`$ be an open normal subgroup,
and let $`M`$ be a finite subgroup with $`K=MH`$. Use the restricted
atlas on $`H`$. For a smooth finite-dimensional complex $`H`$-module $`E`$,
write $`V=\mathrm{Coind}_H^K E`$ for the covariant-function
representation with the right-translation action.

**Proposition.** The representation of $`K`$ on $`V`$ is smooth.
Suppose that $`\eta_i:\mathbb R\to H`$ are smooth curves through the
identity and, for each $`m\in M`$ and $`i`$, either
$`m\eta_i(t)m^{-1}=\eta_i(t)`$ for every $`t`$, or
$`m\eta_i(t)m^{-1}=\eta_i(-t)`$ for every $`t`$. If $`E`$ has level at
most $`c`$ relative to their tangent vectors, then $`V`$ has level at
most $`c`$ relative to the tangent vectors of the same curves in $`K`$.

**Proof.** Evaluation on $`M`$ is injective. For $`h\in H`$, the
evaluation at $`m`$ of the orbit of a coinduced function $`F`$ is

$$
F(mh)=(mhm^{-1})F(m).
$$

The right-hand side is a smooth function of $`h`$ because conjugation
by $`m`$ is smooth on the open subgroup and the inducing action is
smooth. The evaluation points form a finite set. A linear left inverse
to their combined evaluation, expressed in finite-dimensional coordinates,
proves that every orbit map is smooth on $`H`$. Right translation extends
the same assertion to a neighborhood of every point of $`K`$.

For a fixed curve and a fixed evaluation point, covariance intertwines
the action along the curve on $`V`$ with the action of the inducing curve
or its reversal on $`E`$. Differentiating at zero gives the corresponding
identity for the imaginary differentials. If $`b`$ is an eigenvalue
on $`V`$, a nonzero eigenvector has a nonzero evaluation at some $`m\in M`$.
At that point either $`b`$ or $`-b`$ is an inducing eigenvalue.
Consequently $`|b|\leq c`$. $`\square`$

**Corollary.** Suppose the finite subgroup in the proposition is
$`M=A\cap K`$ for the split Cartan $`A`$, and suppose the coinduced module
is semisimple. If the inducing spherical Weyl multiplicity is
irreducible, an irreducible smooth summand of $`V`$ realizes that full
multiplicity and has level at most $`c`$.

**Proof.** The coinduction and summand comparisons select an irreducible
direct summand with the required Weyl multiplicity. Its inclusion
intertwines the action and gives smoothness by restriction to a
finite-dimensional invariant subspace. The inclusion also intertwines
the imaginary differentials. Every eigenvalue on the summand is
therefore an eigenvalue on $`V`$. $`\square`$

In the compact Hausdorff case, complete reducibility gives the
semisimplicity hypothesis. If the inducing type is spherical petite
and has irreducible spherical multiplicity, the selected summand
has level at most two and nonzero spherical multiplicity. Averaging
over $`A\cap K`$ gives a nonzero invariant vector in that summand.
