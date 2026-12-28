---
id: unitary_shimura.finite_nonvanishing
title: Nonvanishing of the weak integral on algebraic sections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_localization
- unitary_shimura.real_multipliers
- harish_chandra.compact_values
- harish_chandra.dual_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FiniteNonvanishing
  declarations:
  - Langlands.RealCoveringGroups.OpenCellFormula.mul_section
  - Langlands.RealCoveringGroups.OpenCellFormula.nonzero_on_sections
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nonvanishing of the weak integral on algebraic sections

**Lemma.** If $`u`$ is left $`H`$-invariant and regular on the algebraic
compact group $`K`$, and $`v`$ is a regular $`H`$-equivariant section with
values in $`E`$, then $`k\mapsto u(k)v(k)`$ is another such section.

**Proof.** Equivariance follows from invariance of $`u`$. The product
takes values in the same finite-dimensional space as $`v`$, and every
scalar coefficient is regular as a product of regular functions.
$`\square`$

**Theorem.** Use the notation for the real form and the quotient $`X`$
of [[node:unitary_shimura.real_multipliers|the algebra of compact
multipliers]]. Assume $`X`$ is compact Hausdorff, the algebra separates
points and the open cell $`\bar N`$ maps to $`X`$ by an open embedding
$`\kappa`$. The measure on $`\bar N`$ is positive on nonempty open sets
and continuous scalar functions are measurable.
Let $`\pi`$ be a rational $`K`$-module with evaluation $`q`$ onto a nonzero
$`(\mathfrak l,H)`$-module $`E`$ such that each regular compact section
is $`k\mapsto q(kv)`$ for some $`v`$. Let $`e`$ map the space of tests
onto $`E^\vee`$. Assume the following formulas hold.

$$
 B_{v,f}(1,1)=e(f)(q(v)),\qquad
 B_{v,f}(n,1)=\ell_{n,f}(q(a(k_n)v)),
$$

where $`p(k_n)=\kappa(n)`$ and $`\ell_{n,f}`$ is complex linear on $`E`$.
If these coefficients are continuous and integrable in $`n`$, there
exist $`v,f`$ with $`\int_{\bar N} B_{v,f}(n,1)\thinspace dn\ne0`$.

**Proof.** Choose a nonzero value of $`q`$ and a
[[node:harish_chandra.dual_separation|finite functional]] not vanishing
on it. Lift the functional through $`e`$. The first formula gives a
nonzero value at $`1`$. By the lemma, multiplying the compact section
by the regular extension of a multiplier produces another compact
section. By the second formula its coefficient is the original one
multiplied by $`u\circ\kappa`$. Apply
[[node:unitary_shimura.compact_localization|compact localization]].
$`\square`$
