---
id: unitary_shimura.real_subgroup_closure
title: Zariski closure inside the original real group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
- AlgebraicGroups.ReductiveGroups
uses:
- reductive_groups.rational_subgroup_closure
- affine_group_schemes.real_points_topology
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealSubgroupClosure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanDerivedIdealClosure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealSubgroupClosureCentralizer
  declarations:
  - Langlands.RealCoveringGroups.exists_realSubgroupClosure
  - Langlands.RealCoveringGroups.exists_continuous_hom_factor_realPoints_closedImmersion
  - Langlands.RealCoveringGroups.exists_realSubgroupClosure_lieSubalgebra_le_differential
  - Langlands.RealCoveringGroups.lie_eq_zero_of_mem_realSubgroupClosure_differential
  - Langlands.RealCoveringGroups.mvfderiv_eval_eq_zero_on_realSubgroupClosure_differential
verification:
  alignment: pending
---

# Zariski closure inside the original real group

**Proposition.** Let $`G`$ be a real affine algebraic group and let
$`L\leq G(\mathbb R)`$ be connected for the topology defined by
regular-function evaluations. There is a smooth geometrically connected
affine algebraic group $`Q`$ and a closed immersion of groups $`i:Q\to G`$
such that every point of $`L`$ is in the image of $`Q(\mathbb R)`$. For
every $`b\in\mathbb R[G]`$, one has $`i^*b=0`$ if and only if $`b`$ vanishes
on $`L`$.

**Proof.** Choose a Hopf spectrum isomorphism
$`\mathrm{Spec}\thinspace A\simeq G`$. The identification of its real points
with the convolution group of real algebra maps $`A\to\mathbb R`$
transports $`L`$ to a subgroup of that group. Give the transported
subgroup the topology of $`L`$. Each coordinate evaluation is continuous
because the relative spectrum comparison identifies it with evaluation
of a global regular function. Apply the
[[node:reductive_groups.rational_subgroup_closure|rational subgroup closure]]
and compose its closed immersion with the Hopf spectrum isomorphism.
The point factorization and vanishing criterion transport through the
same isomorphism. $`\square`$

**Corollary.** Let $`i:Q\to G`$ be a closed immersion of affine real
group schemes. A continuous homomorphism into $`G(\mathbb R)`$ whose
image lies in $`i(Q(\mathbb R))`$ factors as a continuous homomorphism
into $`Q(\mathbb R)`$ followed by $`i`$.

**Proof.** A closed immersion induces a topological embedding on real
points. The inverse of its restriction to its image is a continuous
group isomorphism. Composing with that inverse gives the factorization.
$`\square`$

**Corollary.** Let $`G`$ be a smooth affine real algebraic group and
let $`B`$ be a Lie subalgebra of $`\mathrm{Lie}(G(\mathbb R))`$.
The Zariski closure $`Q`$ of the connected immersed subgroup with
Lie algebra $`B`$ is a smooth geometrically connected closed algebraic
subgroup of $`G`$. The image of $`\mathrm{Lie}(Q(\mathbb R))`$
under the differentiated inclusion contains $`B`$.

**Proof.** The connected immersed integration of $`B`$ maps continuously
to $`G(\mathbb R)`$, so its image is connected. Apply the proposition to
that image. The preceding factorization gives a continuous homomorphism
from the integration to $`Q(\mathbb R)`$, which is smooth by automatic
smoothness of continuous homomorphisms of real Lie groups. The
differential of the immersed inclusion is the composite of the two
differentials and has image $`B`$. $`\square`$

**Corollary.** Let $`B`$ be a Lie subalgebra of the real Lie algebra
of a smooth affine real algebraic group $`G`$, and let $`Q`$ be the
Zariski closure of its connected immersed subgroup. Each vector
centralizing $`B`$ centralizes the differential image of $`Q`$.
Moreover, if a regular function vanishes on the connected immersed
subgroup, its differential at the identity annihilates the differential
image of $`Q`$.

**Proof.** Let $`X`$ centralize $`B`$. The exponential of each element
of $`B`$ fixes $`X`$ under the adjoint action, so the whole immersed
subgroup fixes $`X`$. For every linear functional $`\ell`$ on the ambient
Lie algebra, the regular function $`g\mapsto\ell(\mathrm{Ad}(g)X-X)`$
vanishes on the immersed subgroup, hence on $`Q`$. Separation by
linear functionals gives $`\mathrm{Ad}(q)X=X`$ for every real
point of $`Q`$. Differentiation at the identity gives the Lie
centralizer assertion. For the second assertion, the pullback of
the regular function to $`Q`$ is zero. Differentiate this identity
and apply the chain rule. $`\square`$
