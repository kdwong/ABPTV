---
id: unitary_shimura.real_multipliers
title: Regular scalar functions on the real compact quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.regular_separation
- unitary_shimura.compact_localization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RealMultipliers
  declarations:
  - Langlands.RealCoveringGroups.compactMultipliers
  - Langlands.RealCoveringGroups.compactMultipliers_separate
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular scalar functions on the real compact quotient

**Definition.** Write $`i\colon H\to K`$ for an algebraic homomorphism,
$`a\colon K_{\mathbb R}\to K`$ for the inclusion of the real compact form
and $`p\colon K_{\mathbb R}\to X`$ for the quotient onto
$`X=H_{\mathbb R}\backslash K_{\mathbb R}`$. The real algebra
$`\mathcal A`$ consists of $`u\in C(X,\mathbb R)`$ for which $`u\circ p`$
is the restriction along $`a`$ of a regular left $`i(H)`$-invariant
function on $`K`$. Constants, addition and multiplication preserve
this property.

**Theorem.** Suppose $`H`$ is reductive and restriction on coordinate
rings is surjective. Assume $`p`$ is a quotient map and that $`p(s)=p(t)`$
if and only if $`a(s)`$ and $`a(t)`$ lie in the same left $`i(H)`$-coset.
Assume regular functions restrict continuously along $`a`$. Suppose a
group homomorphism $`\theta\colon K\to K`$ fixes the image of $`a`$,
preserves $`i(H)`$ and has the property that $`\overline{f\circ\theta}`$
is regular whenever $`f`$ is regular. Then $`\mathcal A`$ separates points.

**Proof.** By [[node:harish_chandra.regular_separation|separation of
algebraic cosets]], choose an invariant regular function taking
different values on the given cosets. Multiply it by the inverse
of the difference of these values, obtaining $`f`$. Its real part
on $`K_{\mathbb R}`$ descends to $`X`$, separates the two points, and
is the restriction of $`(f+\overline{f\circ\theta})/2`$. This function
is regular and invariant, as required. $`\square`$

This gives the separation condition of
[[node:unitary_shimura.compact_localization|compact localization]]
when the algebraic and compact real forms are related as in the theorem.
