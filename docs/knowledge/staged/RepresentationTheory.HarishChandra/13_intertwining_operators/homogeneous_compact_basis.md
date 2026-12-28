---
id: unitary_shimura.homogeneous_compact_basis
title: A compact basis lifted by real vectors of nonpositive restricted weights
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.real_minimal_sum
- unitary_shimura.minimal_complement
- harish_chandra.real_complement_basis
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.HomogeneousCompactBasis
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.homogeneous_compact_basis
---

# A compact basis lifted by real vectors of nonpositive restricted weights

**Theorem.** Let $`A`$ be the split embedding, $`\mathfrak n_+`$ and
$`\mathfrak n_-`$ the spans of the given families of positive and
negative restricted weight vectors. Suppose the ambient algebra is
the sum of the two radicals and the split centralizer, and is also
the direct sum of $`\mathfrak n_++\mathfrak a_{\mathbb C}`$ and the
compact algebra. Let $`\sigma`$ be a conjugate-linear involution
preserving the bracket and fixing the split directions and the given
compact generators. Then the compact algebra has a basis $`Y_i`$ in the
real span of the given generators with fixed lifts $`T_i`$ of weight
$`-\gamma_i`$, where $`\gamma_i`$ is zero or a positive multiple of a
positive restricted root, satisfying

$$
 T_i+Y_i\in \mathfrak n_++\mathfrak a_{\mathbb C}.
$$

**Proof.** Set $`T`$ equal to the union of the zero and the prescribed
negative simultaneous weight spaces. Commutation of $`\sigma`$ with
the split adjoint action preserves each such space because the
eigenvalues are real. These spaces and the positive radical span the
algebra by hypothesis. The sum of the positive radical and the split
Cartan is stable by [[node:unitary_shimura.real_minimal_sum|the preceding
lemma]]. Apply the theorem on [[node:harish_chandra.real_complement_basis|a
real complement with prescribed lifts]] to the compact embedding.
$`\square`$
