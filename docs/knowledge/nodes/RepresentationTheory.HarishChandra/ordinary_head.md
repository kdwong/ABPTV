---
id: harish_chandra.ordinary_head
title: The Langlands quotient from the ordinary exponent bound
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.monoform_induction
- harish_chandra.monoform_head
- harish_chandra.dual_admissible
- harish_chandra.dual_simplicity
- harish_chandra.comparison_induction
- harish_chandra.standard_finiteness
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.OrdinaryHead
  declarations:
  - Langlands.HarishChandra.Parabolic.monoform_dual
  - Langlands.HarishChandra.Parabolic.ordinary_head
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Langlands quotient from the ordinary exponent bound

**Theorem.** Let $`P`$ be a parabolic splitting of Harish-Chandra
pairs with reductive Lie algebras, $`E`$ an irreducible admissible
Levi module, $`\nu`$ an invariant Lie character trivial on the
compact Lie algebra and $`a`$ a Levi element acting on $`E`$ by the
scalar $`\omega`$. Put

$$
 V=I_P(E,\nu),\qquad D=I_P(E^\vee,-\nu),\qquad
 \chi=\rho_P(a)-\nu(a)-\omega.
$$

Suppose a finite-dimensional nilpotent Lie algebra $`\mathfrak u`$
maps into $`\mathfrak p`$ with image containing the positive
homogeneous directions of the nilradical for $`a`$. Assume
$`D`$ is finitely generated over $`U(\mathfrak u)`$ and the
$`\mathfrak u`$-coinvariants of the twisted inducing module
$`E^\vee\otimes\mathbb C_{-\nu+\rho_P}`$ are nonzero. Suppose on
$`D`$ the ordinary exponent condition holds for $`a`$, these positive
directions, $`\chi`$, and the kernel of evaluation.

Then $`V^\vee`$ is monoform. If $`V`$ is finitely generated over
$`U(\mathfrak g)`$, there is a greatest proper submodule $`C`$.
The quotient $`V/C`$ is simple and no proper submodule of $`V`$
has a nonzero morphism to $`V/C`$.

**Proof.** On $`E^\vee`$ the same $`a`$ acts by $`-\omega`$.
Admissibility gives the irreducibility of the finite dual, so
[[node:harish_chandra.monoform_induction|the induction criterion]]
applies to $`D`$. Transport by the algebraic isomorphism
$`D\simeq V^\vee`$ and apply
[[node:harish_chandra.monoform_head|the simple quotient theorem]].
$`\square`$

This assertion does not require the Casselman pairing. To identify
the quotient with a submodule of the opposite induction requires
an additional argument.
