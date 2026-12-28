---
id: unitary_shimura.nested_inversions
title: Length additivity from nested inversion sets
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.block_inversions
- unitary_shimura.standard_factorization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.NestedInversions
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.inversions_of_nested
  - Langlands.RealCoveringGroups.StandardIntegral.length_additive_iff_nested
  - Langlands.RealCoveringGroups.StandardIntegral.block_length_of_nested
---

# Length additivity from nested inversion sets

**Lemma.** Let $`P`$ be a finite reduced root system with a fixed
base. Write $`\mathcal I(w)`$ for the set of positive roots made
negative by $`w`$ and $`\ell(w)=|\mathcal I(w)|`$. For any $`u,v`$
in the Weyl group, the following conditions are equivalent.

$$
  \mathcal I(u)\subseteq\mathcal I(vu),
  \qquad
  \ell(vu)=\ell(v)+\ell(u).
$$

Under these conditions
$`\mathcal I(v)=u(\mathcal I(vu)\setminus\mathcal I(u))`$.
Consequently, if $`w_0=1`$ and $`w_{i+1}=v_iw_i`$, nesting of the
successive inversion sets implies
$`\ell(w_n)=\sum_{i<n}\ell(v_i)`$.

**Proof.** The forward inclusion from the displayed difference
into $`\mathcal I(v)`$ follows from the signs. Conversely, if
$`\beta\in\mathcal I(v)`$ and $`u^{-1}\beta`$ is negative, then
$`-u^{-1}\beta`$ lies in $`\mathcal I(u)`$ and is made positive by
$`vu`$, contrary to nesting. Thus $`u^{-1}\beta`$ lies in the
difference. Counting gives length additivity. The converse is
the inversion inclusion for a reduced product. Iteration gives
the last formula. $`\square`$
