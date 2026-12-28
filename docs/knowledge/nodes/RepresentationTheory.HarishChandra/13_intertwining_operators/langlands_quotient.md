---
id: unitary_shimura.langlands_quotient
title: The Langlands quotient for opposite parabolics under the open cell estimates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.parabolic_splitting
- unitary_shimura.analytic_along
- unitary_shimura.real_multipliers
- unitary_shimura.translated_sections
- unitary_shimura.standard_sections
- unitary_shimura.dual_sections
- harish_chandra.opposite_decomposition
- harish_chandra.parabolic_characters
- harish_chandra.iwasawa_splitting
- harish_chandra.unimodular
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LanglandsQuotient
  declarations:
  - Langlands.RealCoveringGroups.langlands_quotient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Langlands quotient for opposite parabolics under the open cell estimates

Let $`(\mathfrak l,H)\subset(\mathfrak g,K)`$ be a closed embedding of
Harish-Chandra pairs. Assume $`\mathfrak g,\mathfrak l,\mathfrak k,\mathfrak h`$
are reductive. Take [[node:harish_chandra.parabolic_splitting|opposite parabolics]]
$`P,\bar P`$ with this Levi pair and grading element $`a\in\mathfrak l`$,
positive on the radical of $`P`$. Let $`\nu`$ be an $`H`$-invariant Lie
character of $`\mathfrak l`$ vanishing on $`\mathfrak h`$. Let $`E`$ be an
irreducible admissible $`(\mathfrak l,H)`$-module. Use normalized induction
and put

$$
 X=I_P(E,\nu),\qquad Y=I_{\bar P}(E,\nu),\qquad D=I_P(E^\vee,-\nu).
$$

Write $`q_X,q_Y,q_D`$ for evaluation at the identity and
$`r=\mathrm{Re}\rho_P(a)`$ for the real part of the half trace.

**Theorem.** Suppose the following real group hypotheses hold.

* The real compact group $`K_0`$ is compact with probability Haar
  measure, and its homomorphism to $`K`$ has Zariski dense image.
  Regular functions restrict to continuous functions. The compact
  quotient, conjugation and open embedding of the opposite radical
  $`\bar N`$ satisfy the hypotheses of
  [[node:unitary_shimura.real_multipliers|compact separation]].
  The measure on $`\bar N`$ gives positive mass to each nonempty open set.
* The maps $`j:E\to S`$ and $`\Lambda:E^\vee\to S^*`$ satisfy
  $`\Lambda(\xi)(j(x))=\xi(x)`$. Real parabolically equivariant sections
  $`\Phi_v,\Psi_w`$ depend linearly on $`v\in X,w\in D`$ and restrict to
  $`j q_X(kv)`$ and $`\Lambda q_D(kw)`$ on $`K_0`$. The common density
  character of the two parabolic actions gives the open cell measure
  formula of [[node:unitary_shimura.translated_sections|translated sections]].
* Translation by $`a_t`$ starts at $`a_0=1`$. The parabolic action on $`S`$
  at $`a_t`$ is multiplication by $`\exp((\nu(a)+r)t)`$. Conjugation by
  $`a_t`$ contracts $`\bar N`$ to $`1`$ as $`t\to+\infty`$ and sends its measure
  to $`\exp(2rt)`$ times that measure. The conjugation maps are measurable
  up to null sets.
* The functions $`\Psi_w(k)(\Phi_v(k a_t))`$ satisfy
  [[node:unitary_shimura.analytic_along|analyticity along the grading element]]
  for the action of $`a`$ on $`X`$. The function
  $`(n,u)\mapsto\Psi_w(u)(\Phi_v(n))`$ is continuous on $`\bar N^2`$.
  For each $`v,w`$ the absolute values of
  $`\Psi_w(a_t n a_t^{-1})(\Phi_v(n))`$ admit an integrable majorant
  independent of all sufficiently large $`t`$, almost everywhere in $`n`$.

Then $`X`$ is a Harish-Chandra module. For every $`v\in X,\xi\in E^\vee`$
the following integral converges absolutely. There is a unique
$`(\mathfrak g,K)`$-morphism $`T:X\to Y`$ satisfying

$$
 \xi(q_Y(Tv))=\int_{\bar N}\Lambda(\xi)(\Phi_v(n))\thinspace dn.
$$

Its kernel is the greatest proper submodule of $`X`$. The image of $`T`$
is an irreducible Harish-Chandra module. If $`\pi:X\to Z`$ is any
irreducible quotient, there is a unique isomorphism $`Z\to\mathrm{im}T`$
whose composite with $`\pi`$ is the map induced by $`T`$.

For each proper submodule $`C`$ of the source, every
$`(\mathfrak g,K)`$-homomorphism from $`C`$ to the image vanishes.

**Proof.** By [[node:harish_chandra.opposite_decomposition|the eigenspace decomposition]],
$`\mathfrak g=\bar{\mathfrak p}\oplus\mathfrak n`$.
Use [[node:harish_chandra.iwasawa_splitting|the invariant compact complement]]
for the infinitesimal Iwasawa decomposition. Reductivity gives vanishing
of the adjoint traces. The normalizing half trace is $`H`$-invariant
and vanishes on the compact intersection by
[[node:harish_chandra.parabolic_characters|the character identities]].
Thus the algebraic hypotheses of
[[node:unitary_shimura.standard_sections|the section theorem]] hold.
Use its compactly normalized duality $`b:D\to X^\vee`$.
The result on [[node:unitary_shimura.dual_sections|dual sections]] supplies the
analytic coefficient with initial value $`f(v)`$ for each $`f\in X^\vee`$.
The real parabolic covariance supplies the values in the open cell
and the translation multiplier. Measurability after contraction follows
by composing with the contraction and dividing by the nonzero
multiplier. The section theorem now gives all the assertions. $`\square`$

**Scope.** The hypotheses concern honest scalar sections and the
open cell estimates. In particular there is no hypothesis about the
existence, image or kernel of the integral operator. Temperedness and
strict positivity enter through the unproved real group inputs to the
estimates. No hypothesis on compact types is used beyond admissibility.
