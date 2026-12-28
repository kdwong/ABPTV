---
id: unitary_shimura.compact_localization
title: Nonvanishing by regular functions on the compact quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.open_cell_translation
- harish_chandra.evaluation_surjective
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactLocalization
  declarations:
  - Langlands.RealCoveringGroups.OpenCellFormula.nonzero_multiplier
  - Langlands.RealCoveringGroups.OpenCellFormula.nonzero_of_multipliers
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nonvanishing by regular functions on the compact quotient

**Lemma.** Let $`\bar N`$ be a topological space with distinguished
point $`1`$ and a measure positive on nonempty open sets. Assume that
continuous scalar functions are measurable. Let $`X`$ be compact Hausdorff,
$`\kappa\colon\bar N\to X`$ an open embedding and
$`\mathcal A\subset C(X,\mathbb R)`$ a unital real subalgebra separating
points. For every continuous integrable $`b\colon\bar N\to\mathbb C`$
with $`b(1)\ne0`$, there exists $`u\in\mathcal A`$ such that

$$
 \int_{\bar N} u(\kappa(n)) b(n)\thinspace dn\ne0.
$$

**Proof.** The displayed integral defines a continuous functional on
$`C(X,\mathbb R)`$ by dominated convergence in the uniform norm. Suppose
it vanishes on $`\mathcal A`$. It then vanishes identically by the real
Stone-Weierstrass theorem. The set on which
$`\mathrm{Re}(b(n)/b(1))>0`$ has open image containing $`\kappa(1)`$.
By Urysohn's lemma choose a nonnegative continuous $`u`$, equal to one
at $`\kappa(1)`$ and zero off this image. After division by $`b(1)`$ the
real part of the integrand is nonnegative and strictly positive near
$`1`$, a contradiction. $`\square`$

**Theorem.** Suppose that for every $`v`$ in a space of sections and
every test $`f`$, the function $`B_{v,f}(n,1)`$ is continuous and integrable.
Suppose that for some $`v,f`$ the value $`B_{v,f}(1,1)`$ is nonzero, and
multiplication of this function by any $`u\circ\kappa`$ with
$`u\in\mathcal A`$ is realized by replacing $`v`$ by another section.
Then at least one of the scalar integrals is nonzero.

**Proof.** Apply the lemma to $`B_{v,f}(\cdot,1)`$ and use the section
realizing the resulting product. $`\square`$

**Remark.** For the open cell in $`X=P\backslash G`$ one takes the
compact quotient $`H_{\mathbb R}\backslash K_{\mathbb R}`$. The two
separate issues are the existence of sections with prescribed
[[node:harish_chandra.evaluation_surjective|values at the identity]]
and realization of the multipliers on regular sections. No assertion
on the density of smooth vectors is needed in the lemma.
