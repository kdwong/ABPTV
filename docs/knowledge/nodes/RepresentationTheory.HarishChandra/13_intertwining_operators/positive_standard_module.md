---
id: unitary_shimura.positive_standard_module
title: The long operator of a standard module in the positive chamber
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.langlands_quotient
- unitary_shimura.induced_sections
- unitary_shimura.tempered_sections
- unitary_shimura.positive_parameter
- unitary_shimura.positive_convergence
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.PositiveStandardModule
  declarations:
  - Langlands.RealCoveringGroups.positive_standard_module
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The long operator of a standard module in the positive chamber

Fix the reductive pairs, opposite parabolics, grading element $`a`$,
irreducible admissible Levi module $`E`$, invariant Lie character $`\nu`$,
and ordinary normalized inductions $`X=I_P(E,\nu)`$,
$`Y=I_{\bar P}(E,\nu)`$, $`D=I_P(E^\vee,-\nu)`$ of the
[[node:unitary_shimura.langlands_quotient|long operator theorem]].
Write $`\rho_K,\rho_D`$ for the compact actions and $`q_X,q_Y,q_D`$
for evaluation at the identity.

**Theorem.** Retain the real compact form, compact quotient, conjugation,
open embedding, density identity and contraction of the long operator
theorem. Suppose the following conditions hold.

1. Every real group element has an Iwasawa factorization
   $`g=i(p(g))j(k(g))`$. The real parabolic actions $`\sigma,\delta`$
   on $`S,S^*`$ have pairing multiplier $`\Delta`$. On the compact
   intersection they restrict on $`j_E(E),\Lambda(E^\vee)`$ to the
   inducing actions. Here $`j_E:E\to S`$ and $`\Lambda:E^\vee\to S^*`$
   satisfy $`\Lambda(\xi)(j_E(x))=\xi(x)`$. The compact factor of $`n`$
   projects to its image in the open cell and $`\Delta(p(n))`$ is the
   open cell density.
2. The real parameter $`\lambda`$ in the reduced system of indivisible
   restricted roots is [[node:unitary_shimura.positive_parameter|strictly positive]]
   for the given Levi $`J`$. The scalar Iwasawa heights $`H_\alpha`$ are
   expressed in fundamental weight coordinates. For $`u`$ in the
   compact Levi, the identity

   $$
      \sum_{\alpha\in\Delta_{\mathrm{simple}}}
        \lambda(\alpha^\vee)H_\alpha(u\cdot n)
        =\mathrm{Re}\nu(\log a_P(n))
   $$

   holds. For each strictly positive parameter $`\lambda'`$ the scalar
   integral of
   $`\exp(\sum_\alpha(\rho_\alpha+\lambda'(\alpha^\vee))H_\alpha(n))`$
   is finite. Here $`\rho_\alpha>0`$ are the coordinates of the minimal
   half sum. See [[node:unitary_shimura.positive_convergence|the rank one proof]]
   under the subgroup coordinate and measure identities.
3. The real Levi action $`\pi`$ on $`S`$ satisfies the weak inequality
   for all individual matrix coefficients between $`j_E(E)`$ and
   $`\Lambda(E^\vee)`$. Assume the action, length bound, height
   monotonicity, compact integral for $`\Xi_M`$, and the scalar
   transformation formulas for $`\sigma,\delta`$ on the open cell of
   [[node:unitary_shimura.tempered_sections|the tempered estimate]].
4. The formulas

   $$
     \Phi_v(g)=\sigma(p(g))j_E(q_X(\rho_K(k(g))v)),\qquad
     \Psi_f(g)=\delta(p(g))\Lambda(q_D(\rho_D(k(g))f))
   $$

   have continuous scalar pairings $`\Psi_f(u)(\Phi_v(n))`$ on
   $`\bar N^2`$. Assume the local holomorphic extension and derivative
   condition along $`a_t`$ of the long operator theorem for the compact
   integrand $`\Lambda(q_D(\rho_D(k)f))(\Phi_v(k a_t))`$.

Then $`X`$ is a Harish-Chandra module. There is a unique simultaneous
intertwiner $`A(\bar P:P:E:\nu):X\to Y`$ with

$$
 \xi(q_Y(A(\bar P:P:E:\nu)v))=
     \int_{\bar N}\Lambda(\xi)(\Phi_v(n))\thinspace dn
 \qquad(v\in X,\space\xi\in E^\vee).
$$

Every integral converges absolutely. The kernel is the greatest proper
submodule of $`X`$, the image is an irreducible Harish-Chandra module,
and every irreducible quotient of $`X`$ is uniquely isomorphic to this
image over $`X`$.

For each proper submodule $`C`$ of the source, every
$`(\mathfrak g,K)`$-homomorphism from $`C`$ to the image vanishes.

**Proof.** Apply [[node:unitary_shimura.induced_sections|extension from compact restriction]]
twice. The displayed formulas therefore give genuine parabolic sections.
Every positive multiple of $`\lambda`$ is strictly positive for the same
Levi. Apply the scalar convergence hypothesis to these multiples.
Together with the weak inequality, the tempered estimate gives the
uniform integrable majorant of the long operator theorem. Apply that
theorem to the two families of sections and substitute the given
Iwasawa expression for $`\Phi_v(n)`$. $`\square`$

**Scope.** This theorem proves the assertion under the stated
real group identities and estimates. An abstract Harish-Chandra pair
alone does not specify the real group, a Haar measure or an inducing
representation of the real Levi.
