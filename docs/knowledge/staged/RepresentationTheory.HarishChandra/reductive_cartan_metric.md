---
id: harish_chandra.reductive_cartan_metric
title: Invariant positive definite extension from the derived Lie algebra
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.twisted_killing_metric
- harish_chandra.compact_abelian_metric
- harish_chandra.osborne_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ReductiveCartanMetric
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.reductive_cartan_metric
---

# Invariant positive definite extension from the derived Lie algebra

**Proposition.** Let $`\tau`$ be a conjugate-linear Lie algebra involution of a finite dimensional reductive complex Lie algebra $`\mathfrak g`$. Suppose that $`\tau`$ commutes with the adjoint action of the compact real group and that $`\mathrm{Re}\kappa(X,\tau X)\leq 0`$ for every $`X\in\mathfrak g`$. There exists an invariant positive definite real inner product $`B`$ on $`\mathfrak g`$ satisfying

$$
 B([Z,X],Y)=-B(X,[\tau Z,Y]).
$$

**Proof.** Add to $`-\mathrm{Re}\kappa(X,\tau Y)`$ the pullback of an invariant positive definite form on the real abelianization. Both summands are nonnegative on the diagonal. A vector with zero square for their sum belongs to the derived algebra by the second summand, and vanishes by the first. Invariance follows from invariance of the Killing form and the compact average. The second summand vanishes on every bracket in either argument. Invariance of the Killing form under the Lie algebra action and $`\tau^2=1`$ give the asserted identity for the first summand. $`\square`$
