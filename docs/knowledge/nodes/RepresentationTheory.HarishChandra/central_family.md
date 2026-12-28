---
id: harish_chandra.central_family
title: Induction in the presence of a split centre
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_projection
- harish_chandra.pair_projection
- harish_chandra.is_compact_family
- harish_chandra.central_action
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.CentralFamily
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.central
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Induction in the presence of a split centre

**Theorem.** Let $`r,s`$ be the projections to the original ambient
and Levi Lie algebras. Suppose $`r`$ is a projection of pairs and
there is a compatible parabolic projection as in
[[node:harish_chandra.parabolic_projection]], with the same
compact Levi inclusion. For each parameter $`z`$ choose a
$`K`$-invariant character $`c_z`$ of the enlarged ambient algebra
trivial on compact directions. Let $`d`$ denote the original Levi
action and let $`d_1=d\circ s+\chi I`$. If

$$
 c_z(X)=\chi(q_1 X)+\nu_{1,z}(q_1 X)-\nu_z(sq_1 X)
               \quad(X\in\mathfrak p_1),
$$

then the action $`\sigma_z\circ r+c_z I`$ on the same compact
sections realizes normalized induction of $`d_1`$ twisted by
$`\nu_{1,z}`$.

**Proof.** Compatibility follows from
[[node:harish_chandra.pair_projection]]. The first summand has
evaluation given by the original inducing action, with its
half trace transported by the radical isomorphism. The second
summand adds the displayed scalar, giving precisely the new
evaluation identity. The compact sections and the separating
property of evaluation are unchanged. $`\square`$
