---
id: harish_chandra.radical_multipliers
title: First derivatives on the common compact realization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_direction
- harish_chandra.compact_symbols
- harish_chandra.jet_scalars
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.RadicalMultipliers
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.linear_evaluation
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.linear_compact
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.linear_jet
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.linear_commute
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.linear_slope
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# First derivatives on the common compact realization

For an affine spectral line and a regular direction let
$`D=\sigma_0,\space M_X=\sigma_1(X)-\sigma_0(X)`$ on the common compact
space. Denote evaluation by $`q`$.

**Lemma.** One has $`q M_X=\eta(X)q`$ and
$`[D_Z,M_X]=M_{[Z,X]}`$ for $`Z\in\mathfrak k`$. The $`M_X`$ are
commuting scalar multipliers at evaluation. For $`X,Y`$ in the
opposite radical and $`j_-Y=U+Z`$ in the infinitesimal Iwasawa
sum, one has

$$
 qD_{j_-Y} M_{j_-X}=\eta([Z,j_-X])q.
$$

**Proof.** Subtract the two parabolic evaluation laws, using that
the compact differential is fixed. Subtract the two bracket
laws to obtain the commutator with $`D_Z`$. This proves membership
in the space of multipliers. Evaluation at each translate of $`1`$
gives a scalar, so the commutators vanish by separation. For the
last assertion, $`qM_{j_-X}=0`$ and hence $`qD_U M_{j_-X}=0`$.
Commute $`D_Z`$ through the remaining term. $`\square`$
