---
id: unitary_shimura.long_parabolic
title: The long operator between opposite normalized inductions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.normalized_induction
- unitary_shimura.open_cell_formula
- unitary_shimura.standard_module_image
- harish_chandra.dual_evaluation
- harish_chandra.compact_restriction
- harish_chandra.standard_finiteness
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LongParabolic
  declarations:
  - Langlands.RealCoveringGroups.long_parabolic
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The long operator between opposite normalized inductions

**Notation.** Let $`P`$ and $`\bar P`$ be opposite parabolics with common
Levi $`L`$, and write $`H=K\cap L`$. Let $`E`$ be an irreducible admissible
algebraic $`(\mathfrak l,H)`$-module. For a character $`\nu`$ of $`\mathfrak l`$
put

$$
 X=I_P(E,\nu),\qquad Y=I_{\bar P}(E,\nu)
$$

in the sense of [[node:harish_chandra.normalized_induction|ordinary
normalized induction]]. For a Langlands standard module one takes
$`E`$ tempered and $`\mathrm{Re}\nu`$ strictly positive on the coroots
of the nilradical of $`P`$.

**Theorem.** Assume the following conditions.

1. The compact inclusion is algebraic and
   $`\mathfrak g=\mathfrak p+\mathfrak k`$. The Levi sections agree in
   $`\mathfrak g`$ and the two half traces on the Levi have opposite signs.
   There is a split direction $`a`$ centralizing the Levi and fixed by $`H`$
   whose negative weight spaces span the opposite nilradical.
2. A parabolic morphism $`\delta\colon X^\vee\to E^\vee`$ for the dual
   inducing data has separating translates. Equivalently its Frobenius
   lift $`X^\vee\hookrightarrow I_P(E^\vee,-\nu)`$ is injective. Use its
   [[node:harish_chandra.dual_evaluation|evaluation]] $`e`$ at the identity.
3. The analytic coefficients along $`a`$ satisfy the
   [[node:unitary_shimura.open_cell_formula|open cell formula]] with an
   integrable majorant. The integrand at the second argument $`1`$ vanishes
   on $`\ker e`$, and one scalar integral is nonzero.

Then $`X`$ is a Harish-Chandra module. There is exactly one morphism
$`T\colon X\to Y`$ with

$$
 (ef)((Tv)(1))=\int_{\bar N} B_{v,f}(n,1)\thinspace dn.
$$

Its image is an irreducible Harish-Chandra module, its kernel is the
greatest proper submodule of $`X`$, and every simple quotient of $`X`$
is uniquely isomorphic over $`X`$ to this image.

For each proper submodule $`C`$ of the source, every
$`(\mathfrak g,K)`$-homomorphism from $`C`$ to the image vanishes.

**Proof.** The two identities on $`e`$ and separation by translates
follow from dual evaluation. Apply the
[[node:unitary_shimura.standard_module_image|image theorem from the open cell formula]].
The infinitesimal decomposition and admissibility of $`E`$ imply
[[node:harish_chandra.compact_restriction|admissibility of $`X`$]].
The assertion on finite generation of $`X`$ and of its image follows from
[[node:harish_chandra.standard_finiteness|the greatest proper kernel]].
$`\square`$

This is the implication from the stated hypotheses. The estimates for
real groups and the realization of duality are distinct assertions.
