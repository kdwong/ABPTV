---
id: affine_group_schemes.multiplication_is_coalgebra_hom
title: Multiplication of a Bialgebra Is a Coalgebra Hom
kind: lemma
status: admitted
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- foundations.hopf_algebras
lean:
  repository: mathlib
  modules:
  - Mathlib.RingTheory.Bialgebra.TensorProduct
  declarations:
  - Bialgebra.mulCoalgHom
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: "Does this require commutativity of A?"
  verdict: The result follows from the bialgebra axioms for any bialgebra over a commutative ring.
tags:
- bialgebra
- coalgebra
- lemma
- linear-algebraic-groups
---

# Multiplication of a Bialgebra Is a Coalgebra Hom

Let $`R`$ be a commutative ring and $`A`$ an $`R`$-bialgebra with coproduct
$`\Delta`$ and counit $`\varepsilon`$.

**Lemma.** The multiplication $`m:A\otimes_R A\to A`$ is a coalgebra
homomorphism for the tensor product coalgebra.

**Proof.** Write $`\Delta(a)=\sum a_1\otimes a_2`$ and similarly for $`b`$.
Since $`\Delta`$ and $`\varepsilon`$ are algebra homomorphisms,

$$
\Delta(ab)=\sum a_1 b_1\otimes a_2 b_2,\qquad
\varepsilon(ab)=\varepsilon(a)\varepsilon(b).
$$

These are precisely the two coalgebra homomorphism identities on pure
tensors, which span $`A\otimes_R A`$. $`\square`$

For a separate treatment see [the earlier HopfObjectBridge construction](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/AlgebraicGeometry/HopfObjectBridge.lean).
