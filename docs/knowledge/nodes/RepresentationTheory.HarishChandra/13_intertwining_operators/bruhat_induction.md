---
id: unitary_shimura.bruhat_induction
title: The algebraic long map from the Bruhat weights and Casselman duality
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.bruhat_weights
- harish_chandra.jacquet_induction
- harish_chandra.jacquet_ordinary
- harish_chandra.compact_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.BruhatInduction
  declarations:
  - Langlands.RealCoveringGroups.bruhat_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The algebraic long map from the Bruhat weights and Casselman duality

**Theorem.** Let $`P,\bar P`$ be opposite splittings with common Levi,
$`E`$ an irreducible admissible Levi module, and $`\nu`$ a normalized
induction parameter as in
[[node:harish_chandra.jacquet_induction|the Jacquet image theorem]].
Let $`a`$ grade the nilradical and act by $`\omega`$ on $`E`$. Take the
real restricted root system, an element $`x`$ in the indicated positive
face and a parameter $`\xi`$ strictly positive off the Levi, with
$`\xi(x)=\mathrm{Re}\nu(a)`$. Put $`D=I_P(E^\vee,-\nu)`$.
Assume that $`D/\mathfrak nD`$ is Harish-Chandra for the Levi,
separated for the powers of the minimal Levi nilradical, and that
the restricted Casselman pairing for $`I_P(E,\nu)`$ exists at
$`\chi=\rho_P(a)-\nu(a)-\omega`$.

Suppose that the minimal Jacquet module in the full dual of $`D`$ has
a finite filtration starting with forms vanishing on the kernel of
evaluation. Assume that each successive quotient is spanned by
generalized weights of the contragredient grading with real parts

$$
 -\mathrm{Re}\rho_P(a)+\mathrm{Re}\omega+
 (w\xi)(x)-\sum_{\alpha\in J} c_\alpha(w\alpha)(x)-d,
$$

where $`w`$ is a minimal coset representative, $`c_\alpha,d\ge0`$,
and $`w=1`$ requires $`d>0`$. Then a long morphism into $`I_{\bar P}(E,\nu)`$
exists and its kernel is the greatest proper submodule. Its image is
the unique irreducible quotient with multiplicity one. Both source
and image are Harish-Chandra modules.

**Proof.** The kernel of evaluation on $`D`$ is stable under $`a`$ by
infinitesimal equivariance. Substitute $`\xi(x)=\mathrm{Re}\nu(a)`$
in the weight formula. The
[[node:unitary_shimura.bruhat_weights|strict weight inequality]]
and the [[node:harish_chandra.jacquet_ordinary|ordinary exponent criterion]]
give the missing exponent estimate. Apply
[[node:harish_chandra.jacquet_induction|the Jacquet image theorem]].
$`\square`$

**Remark.** The existence of the filtration with the displayed
description of the weights is an input. For the relevant twisted
induction calculation in the connected semisimple linear case see
[Abe, Theorem 6.1 and Lemma 6.3](https://ems.press/content/serial-article-files/41170#page=30)
with trivial character, and the automatic continuity comparison in §7.
