---
id: reductive_groups.rational_subgroup_closure
title: Zariski closure of a subgroup of rational points
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ReductiveGroups
topics:
- AlgebraicGroups.ReductiveGroups
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.affine_algebraic_groups
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ReductiveGroups.RationalSubgroupClosure
  declarations:
  - Langlands.ReductiveGroups.rationalSubgroupVanishingHopfIdeal
  - Langlands.ReductiveGroups.rationalSubgroupClosure
  - Langlands.ReductiveGroups.rationalSubgroupClosure_factors_point
  - Langlands.ReductiveGroups.rationalSubgroupClosure_pullback_eq_zero_iff
  - Langlands.ReductiveGroups.rationalSubgroupClosure_tensor_eq_zero
  - Langlands.ReductiveGroups.isReduced_tensor_rationalSubgroupClosure
  - Langlands.ReductiveGroups.connectedSpace_spectrum_tensor_rationalSubgroupClosure
  - Langlands.ReductiveGroups.geometricallyReduced_rationalSubgroupClosure
  - Langlands.ReductiveGroups.geometricallyConnected_rationalSubgroupClosure
  - Langlands.ReductiveGroups.smooth_rationalSubgroupClosure
  - Langlands.ReductiveGroups.rationalSubgroupClosureEvaluation
verification:
  alignment: pending
---

# Zariski closure of a subgroup of rational points

**Proposition.** Let $`G`$ be an affine group scheme over a field $`k`$, and
let $`S`$ be a subgroup of $`G(k)`$. The functions vanishing on $`S`$ form a
Hopf ideal $`I`$ in the coordinate Hopf algebra $`A=k[G]`$. The closed
subgroup scheme $`\mathrm{Spec}(A/I)`$ contains $`S`$ in its group of
$`k`$-points and is geometrically reduced. If $`G`$ is of finite type, this
closed subgroup scheme is smooth. If $`k`$ has a $`T_1`$ topology and $`S`$
has a connected topology for which all evaluations of regular functions
are continuous, the closed subgroup scheme is geometrically connected.

**Proof.** Set $`Q=A/I`$. The evaluations $`p:Q\to k`$, for $`p\in S`$,
separate the elements of $`Q`$. For every $`k`$-algebra $`B`$, the maps
$`p\otimes 1:Q\otimes_k B\to B`$ separate the elements of $`Q\otimes_k B`$.
Indeed, a basis of $`B`$ over $`k`$ expresses each element as a finite sum
with coefficients in $`Q`$, and these coefficients are detected by
the evaluations.

The identity and inverse in $`S`$ give $`\varepsilon(I)=0`$ and
$`\iota(I)\subseteq I`$, where $`\varepsilon`$ and $`\iota`$ denote the counit
and antipode. For $`a\in I`$, the image of $`\Delta(a)`$ in $`Q\otimes_k Q`$
vanishes under each $`p\otimes q`$ with $`p,q\in S`$, since its value is
$`(pq)(a)`$. Applying the separation assertion in each factor gives
$`\Delta(I)\subseteq I\otimes_k A+A\otimes_k I`$. Thus $`I`$ is a Hopf
ideal, and each evaluation at a point of $`S`$ factors through $`Q`$.

For every field extension $`K/k`$, a nilpotent element of $`Q\otimes_k K`$
has zero image under every $`p\otimes 1`$ and is therefore zero. This
proves geometric reducedness. The finite-type smoothness assertion
follows from the smoothness criterion for geometrically reduced group
schemes over a field.

To prove geometric connectedness, let $`e`$ be an idempotent of
$`Q\otimes_k K`$. For every $`p\in S`$, $`(p\otimes 1)(e)`$ is zero or one.
Choose a $`k`$-linear functional $`\ell:K\to k`$ with $`\ell(1)=1`$. The
function $`p\mapsto\ell((p\otimes 1)(e))`$ is the evaluation of the
element $`(1\otimes\ell)(e)`$ of $`Q`$, so it is continuous. Its image lies
in the discrete subspace $`\lbrace0,1\rbrace`$ of $`k`$ and is constant by
connectedness. Hence $`(p\otimes 1)(e)`$ has the same value for every
$`p\in S`$, and separation gives $`e=0`$ or $`e=1`$. The spectrum of
$`Q\otimes_k K`$ is nonempty because evaluation at the identity extends
to a $`K`$-point. It follows that this spectrum is connected.
$`\square`$
