---
id: harish_chandra.radical_levi
title: Levi covariance in the formal opposite induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.radical_action
- harish_chandra.opposite_action
- harish_chandra.jet_levi
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.RadicalLevi
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.radical_levi
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Levi covariance in the formal opposite induction

**Proposition.** Suppose the common compact realization is given
for a regular direction, and the first derivative form $`C`$ is
equipped with dual families. Let $`Q_n`$ be the formal evaluations
obtained by solving the nilradical equations. For each Levi element
$`Y`$ they satisfy

$$
 Q_n\sigma_0(Y)+Q_{n+1}(\sigma_1(Y)-\sigma_0(Y))
 =C^-_0(Y)Q_n+(C^-_1(Y)-C^-_0(Y))Q_{n+1},
$$

where $`C^-_z`$ is the normalized opposite action on the inducing space.

**Proof.** Apply infinitesimal covariance of the evaluation
coefficients to the adjoint action of $`Y`$ on the opposite radical.
The trace on this radical changes the original action at zero to
$`C^-_0(Y)`$. The difference between the actions at one and zero
is the same for both splittings. $`\square`$
