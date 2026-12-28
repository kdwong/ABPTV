---
id: harish_chandra.jet_moment
title: An identity for the extended action
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_divergence
- harish_chandra.jet_lift
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetMoment
  declarations:
  - Langlands.HarishChandra.Jet.moment
  - Langlands.HarishChandra.Jet.moment_apply
  - Langlands.HarishChandra.Jet.moment_extension
  - Langlands.HarishChandra.Jet.moment_vanish
  - Langlands.HarishChandra.Jet.IsAffineAction.order_le_add
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An identity for the extended action

With the extended derivatives $`\Sigma_X`$ fix a basis $`d_i`$ with
coordinates $`d^i`$. Suppose $`S`$ is an antirepresentation and
$`R S_X=S_X R-S_{yX}`$. Put
$`m(u,b)=Ru+\sum_i S_{d_i}b(d^i)`$.

**Lemma.** One has $`m\Sigma_X=S_Xm`$. If $`Rq=0`$, the map $`m`$
kills all derivatives of $`(q,0)`$. For any affine action,
the space of derivatives of order at most $`n`$ for $`S`$ is
contained in that for $`S+T`$.

**Proof.** In the expansion of $`m\Sigma_X`$ the sum coming from
$`d^i(yX)`$ gives $`S_{yX}u`$. Moving $`\mathrm{ad}X`$ from
the dual factor to the first factor gives
$`-\sum_i S_{[X,d_i]}b(d^i)`$. This cancels the commutator
arising from moving $`S_X`$ to the left, by the right bracket
relation. This proves the first assertion and hence the second.
For the last use induction on the order, writing
$`S_X=(S+T)_X-T_X`$ and using that the second term lowers
the order. $`\square`$
