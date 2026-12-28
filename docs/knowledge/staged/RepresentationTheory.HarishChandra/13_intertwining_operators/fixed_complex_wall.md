---
id: unitary_shimura.fixed_complex_wall
title: Pointwise fixation of the complexified wall
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.relative_levi
- unitary_shimura.real_wall_kernel
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.FixedComplexWall
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.fixed_complex_wall
---

# Pointwise fixation of the complexified wall

**Lemma.** Let $`(\mathfrak l,H)`$ be a Levi pair of the wall
$`\ker f`$ in the real vector space $`V`$, with embedding $`n`$ of
the original Levi and real split map $`J`$. Suppose that $`f(u)=1`$.
For every $`k\in H`$ and $`z\in\mathbb C\otimes_{\mathbb R} V`$,
$`\mathrm{Ad}(k)`$ fixes

$$
nJ_{\mathbb C}(z)-f_{\mathbb C}(z)nJ(u).
$$

**Proof.** For $`v\in V`$, the vector $`v-f(v)u`$ belongs to $`\ker f`$.
By definition, $`H`$ fixes $`nJ(v-f(v)u)`$. Multiplication by a scalar
$`c\in\mathbb C`$ gives the assertion for $`c\otimes v`$. Such tensors
span the complexification. $`\square`$
