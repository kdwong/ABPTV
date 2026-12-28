---
id: unitary_shimura.standard_sections
title: The standard operator and its irreducible image from the open cell estimates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.standard_quotient
- unitary_shimura.section_coefficients
- harish_chandra.evaluation_surjective
- unitary_shimura.real_multipliers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardSections
  declarations:
  - Langlands.RealCoveringGroups.standard_sections
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The standard operator and its irreducible image from the open cell estimates

**Theorem.** Use the algebraic parabolic hypotheses of
[[node:unitary_shimura.standard_quotient|the quotient theorem with
canonical pairing]]. Suppose the compact Levi is closed, with a
surjective restriction on coordinate rings. Take the real compact forms,
quotient map and conjugation of [[node:unitary_shimura.real_multipliers|the
separation theorem for real multipliers]]. Let $`E`$ be a nonzero
irreducible admissible $`(\mathfrak l,H)`$-module, $`\nu`$ a Lie character
of $`\mathfrak l`$ and

$$
 X=I_P(E,\nu),\quad D=I_P(E^\vee,-\nu),\quad Y=I_{\bar P}(E,\nu).
$$

There is a compactly normalized isomorphism $`b\colon D\to X^\vee`$.
Both $`q_X\colon X\to E`$ and $`e=q_D b^{-1}\colon X^\vee\to E^\vee`$
are surjective, where $`q_X,q_D`$ denote evaluation.

Let $`S`$ be a complex vector space with linear maps
$`j_E\colon E\to S`$ and $`\lambda\colon E^\vee\to S^*`$ satisfying
$`\lambda(\xi)(j_E(v))=\xi(v)`$. Suppose that
$`\Phi_v(1)=j_E(q_Xv)`$ and $`\Psi_f(1)=\lambda(e(f))`$.
Assume the open embedding, measure, Iwasawa covariance, translation
identities, continuity, measurability, integrable majorant and
integral expression for the coefficients of
[[node:unitary_shimura.section_coefficients|the open cell lemma]],
where $`z=\nu(a)`$ and $`r=\mathrm{Re}\rho_P(a)`$ on the split
direction. Assume the coefficients are analytic along this direction
with the algebraically prescribed initial values and derivatives.

Then $`X`$ is a Harish-Chandra module. The following scalar integrals
converge absolutely and there is a unique simultaneous
intertwiner $`T\colon X\to Y`$ such that

$$
 \xi(q_Y(Tv))=\int_{\bar N}\lambda(\xi)(\Phi_v(\iota n))\thinspace dn
 \qquad(v\in X,\space\xi\in E^\vee).
$$

The kernel of $`T`$ is the greatest proper submodule of $`X`$, and the
image of $`T`$ is an irreducible Harish-Chandra module. For every
surjective morphism $`q\colon X\to Z`$ to a simple module there is a
unique isomorphism $`\alpha\colon Z\to\mathrm{im}T`$ with
$`\alpha q(v)=Tv`$ for all $`v`$.

For each proper submodule $`C`$ of the source, every
$`(\mathfrak g,K)`$-homomorphism from $`C`$ to the image vanishes.

**Proof.** Take the compactly normalized duality isomorphism. By
[[node:harish_chandra.evaluation_surjective|surjectivity of evaluation]]
applied to the two inducing modules, both indicated evaluations are
onto. The compact inclusion and real form give a separating algebra
of regular multipliers. Apply the open cell lemma to obtain the
rescaled integral formula and its nonvanishing. The functional for a
test in $`\ker e`$ vanishes by linearity of $`\lambda`$. The quotient
theorem with canonical pairing now applies. Surjectivity of $`e`$ makes
the formula for all $`e(f)`$ equivalent to the asserted formula for
every $`\xi`$. The integrable majorant bounds the limiting integrand
almost everywhere by passage to a sequence tending to infinity, so
the integrals converge absolutely. $`\square`$

**Scope.** This is an implication from explicit analytic hypotheses.
No intertwiner, irreducible quotient, nonzero integral, distinguished
compact type, or embedding of the contragredient is among them.
