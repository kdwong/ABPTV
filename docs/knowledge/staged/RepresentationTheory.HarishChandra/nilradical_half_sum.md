---
id: harish_chandra.nilradical_half_sum
title: The half sum determined by the minimal nilradical of a Levi
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_traces
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.NilradicalHalfSum
  declarations:
  - Langlands.HarishChandra.Parabolic.IsNilradicalHalfSum
---

# The half sum determined by the minimal nilradical of a Levi

**Definition.** Let $`X`$ be the real restricted weight space.
Let $`H_y`$ be the split directions indexed by $`y\in X^*`$ in
a Levi algebra $`\mathfrak l`$. Let $`N`$ span its minimal
nilradical $`\mathfrak u_M`$. A weight $`\rho_M\in X`$ is the
*half sum of the positive restricted roots of the Levi with
multiplicities* if $`\mathfrak u_M`$ is invariant under each
$`\mathrm{ad}H_y`$ and

$$
 y(\rho_M)=\tfrac12
 \mathrm{tr}(\mathrm{ad}H_y|_{\mathfrak u_M})
 \quad(y\in X^*).
$$

The endomorphism used in the trace is determined by its
composition with the inclusion of $`\mathfrak u_M`$. The trace
counts every root space with its full dimension.
