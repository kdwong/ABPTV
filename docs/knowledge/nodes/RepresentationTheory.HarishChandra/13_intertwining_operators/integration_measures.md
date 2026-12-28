---
id: unitary_shimura.integration_measures
title: Haar measures in the composition of standard integrals
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.parabolic_integrals
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.IntegrationMeasures
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.haar_product
  - Langlands.RealCoveringGroups.StandardIntegral.subgroup_product
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Haar measures in the composition of standard integrals

**Lemma.** Let $`A,B,U`$ be measurable groups, $`i\colon A\to U`$ and
$`j\colon B\to U`$ homomorphisms. Suppose

$$
 d\colon B\times A\longrightarrow U,\qquad d(b,a)=i(a)j(b)^{-1}
$$

is a measurable isomorphism of measure spaces before a measure is fixed,
that is, a bijection measurable in both directions. Let $`\mu,\nu`$ be
left invariant measures on $`A,B`$, and $`\xi`$ a left and right invariant
measure on $`U`$, all $`\sigma`$-finite. If the measures $`\nu\otimes\mu`$
and $`(d^{-1})_*\xi`$ agree on one set of finite positive measure, then
$`d_*(\nu\otimes\mu)=\xi`$.

**Proof.** Left multiplication by $`(b_0,a_0)`$ in $`B\times A`$ corresponds
under $`d`$ to $`u\mapsto i(a_0)u j(b_0)^{-1}`$. Hence $`(d^{-1})_*\xi`$ is
left invariant. Uniqueness of invariant measures gives proportionality
to $`\nu\otimes\mu`$, and the specified normalization gives equality.
Push forward by $`d`$. $`\square`$

**Corollary.** Suppose in addition $`\nu`$ is invariant under inversion.
For any measurable homomorphism $`k\colon U\to G`$ with $`i,j`$ measurable,
the measures on $`G`$ given by the three inclusions satisfy

$$
 m_*\big((k j)_*\nu\otimes (k i)_*\mu\big)=k_*\xi,\qquad
 m(b,a)=ab.
$$

**Proof.** First invert the $`B`$ variable in the lemma and then apply
$`k`$. This gives precisely the product law in
[[node:unitary_shimura.parabolic_integrals|the composition theorem]]. $`\square`$
