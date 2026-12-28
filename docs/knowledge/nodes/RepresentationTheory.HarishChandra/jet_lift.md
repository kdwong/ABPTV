---
id: harish_chandra.jet_lift
title: The formal solution with one extra adjoint factor
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_diagonal
- harish_chandra.jet_equivariance
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetLift
  declarations:
  - Langlands.HarishChandra.Jet.IsAffineAction.extension
  - Langlands.HarishChandra.Jet.IsDualPair.extension_fst
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The formal solution with one extra adjoint factor

**Proposition.** Suppose $`S,T,q`$ satisfy the criterion by invariant
scalar multipliers. For any derivation $`y`$ the extended action
$`\Sigma,T^\Delta,(q,0)`$ satisfies the affine action conditions
with the same bilinear form. Its formal solution projects to
that for $`S,T,q`$.

**Proof.** The diagonal images of the invariant subspace of
multipliers still preserve the initial line. Their commutators
with $`\Sigma_X`$ are the diagonal images of the commutators
with $`S_X`$. The principal multipliers annihilate the initial
pair and the first derivatives give the same scalar. Apply
the criterion and then naturality for the first projection.
$`\square`$
