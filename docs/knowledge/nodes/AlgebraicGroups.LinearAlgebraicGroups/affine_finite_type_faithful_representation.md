---
id: linear_algebraic_groups.affine_finite_type_faithful_representation
title: Affine Finite-Type Groups Have Faithful Finite-Dimensional Representations
kind: theorem
status: admitted
primary_topic: AlgebraicGroups.LinearAlgebraicGroups
topics:
- AlgebraicGroups.LinearAlgebraicGroups
uses:
- affine_group_schemes.algebraic_group_definition
- affine_group_schemes.faithful_linear_representation_definition
- affine_group_schemes.hopf_spec_essential_image_affine
- affine_group_schemes.finite_dim_subcomodule_lemma
- linear_algebraic_groups.embedding_theorem
verification:
  statement: accepted
generality:
  reviewed: true
  prompt: "Is the theorem stated for arbitrary algebraic groups over an arbitrary field?"
  verdict: "Yes. No characteristic, separability, or smoothness assumption on $k$; no smoothness assumption on $G$."
tags:
- embedding-theorem
- theorem
- linear-algebraic-groups
---

# Affine Finite-Type Groups Have Faithful Finite-Dimensional Representations

Let $`k`$ be a field and $`G`$ an
[[node:affine_group_schemes.algebraic_group_definition|algebraic group]]
over $`\mathrm{Spec}\thinspace k`$. Then $`G`$ admits a
[[node:affine_group_schemes.faithful_linear_representation_definition|faithful finite-dimensional representation]].
Equivalently, $`G`$ is isomorphic, as a group scheme over
$`\mathrm{Spec}\thinspace k`$, to a closed subgroup scheme of some
$`\mathrm{GL}_n`$.

This is the signature theorem of affine algebraic groups (Springer
§2.3.7, Borel §1.10, Waterhouse §3.4, Milne §4.9). In this project the
statement is recorded as the proposition
$`\texttt{HasFaithfulLinearRepresentation}\thinspace k\thinspace G`$. The proof is the
subject of Phase B (Hopf algebra correspondence + finite-generation
lemma for comodules + regular representation argument); see
[[node:linear_algebraic_groups.embedding_theorem|the embedding theorem]].

*Proof.* (Statement form here; proof in
[[node:linear_algebraic_groups.embedding_theorem|the embedding theorem]].)

The proof proceeds as follows:

1. Apply the
   [[node:affine_group_schemes.hopf_spec_essential_image_affine|Hopf algebra correspondence]]
   to identify $`G`$ with $`\mathrm{Spec}\thinspace A`$ for a finitely
   generated commutative Hopf $`k`$-algebra $`A`$.
2. Apply
   [[node:affine_group_schemes.finite_dim_subcomodule_lemma|finite generation of comodules]]
   to find a finite-dimensional $`G`$-stable subspace
   $`W \subseteq A`$ containing a $`k`$-algebra generating set of $`A`$.
3. The coaction of $`A`$ on $`W`$ defines a representation
   $`\rho : G \to \mathrm{GL}(W)`$; the corresponding ring
   homomorphism is surjective because $`W`$ generates $`A`$, so
   $`\rho`$ is a closed immersion.
$`\square`$

The earlier Lean edition contains the formalization in [`FaithfulRepresentation.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/AlgebraicGeometry/FaithfulRepresentation.lean#L124).
