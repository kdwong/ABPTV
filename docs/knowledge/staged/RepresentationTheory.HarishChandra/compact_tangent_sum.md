---
id: harish_chandra.compact_tangent_sum
title: Addition of tangent directions of a compact real form
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_real_form
- harish_chandra.invariant_coefficient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactTangentSum
  declarations:
  - Langlands.HarishChandra.Jacquet.curve_product_derivative
  - Langlands.HarishChandra.Jacquet.CompactRealForm.tangent_span
---

# Addition of tangent directions of a compact real form

**Lemma.** Let $`K_c\to K`$ be a compact real form. A velocity at the
identity is evaluated on every regular function on $`K`$. The product of
two curves through the identity with velocities $`X,Y`$ has velocity
$`X+Y`$. For each vector $`D`$ in the real span of the given compact
directions and each $`k\in K_c`$ there is a curve through $`k`$ differentiating
all regular functions by the left-invariant derivation associated to $`D`$.

**Proof.** For a regular function $`f`$ write
$`f(xy)=\sum_i a_i(x)b_i(y)`$ using its comultiplication. Apply the
product rule term by term at the identity. The contribution of the
first derivatives of the $`a_i`$ is $`Xf(1)`$, since
$`\sum_i a_i(x)b_i(1)=f(x)`$. The other contribution is $`Yf(1)`$.
Real multiples are obtained by real linear reparametrization, and the
zero vector by a constant curve. This proves existence for the real
span. Left translation gives the assertion at $`k`$ by invariance of the
derivation. $`\square`$
