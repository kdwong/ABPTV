---
id: unitary_shimura.tempered_monoform
title: Monoformness and the simple quotient from one minimal Bruhat expansion
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_tests
- harish_chandra.minimal_monoform
- harish_chandra.evaluation_coinvariants
- harish_chandra.monoform_head
- harish_chandra.comparison_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedMonoform
  declarations:
  - Langlands.RealCoveringGroups.tempered_monoform
  - Langlands.RealCoveringGroups.tempered_head
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Monoformness and the simple quotient from one minimal Bruhat expansion

**Theorem.** Let $`V=I_P(E,\nu)`$ have irreducible admissible inducing representation, and let $`D=I_P(E^\vee,-\nu)`$. Let $`a`$ act on $`E`$ by $`\omega`$ and let $`\mathrm{Re}(\rho_P(a)-\nu(a)-\omega)=x(\rho_m-\xi)`$. Assume the root conditions and minimal Bruhat expansion for $`D`$, the ordinary tempered exponent criterion for $`E^\vee`$ with nonzero minimal Levi coinvariants, and that $`D`$ is finitely generated over the enveloping algebra of the minimal nilradical. Then $`D`$ is monoform. If $`V`$ is finitely generated over $`U(\mathfrak g)`$, it has a greatest proper submodule and simple quotient. Every morphism from any proper submodule to the simple quotient is zero.

**Proof.** At a Levi root vector evaluate the commutator identity on the corresponding coroot to obtain a nonzero eigenvalue. The contragredient action of $`a`$ is $`-\omega`$. The ordinary Levi coinvariants are finite dimensional by surjectivity of evaluation on minimal coinvariants. Apply the individual torsion estimate to $`D`$ and the minimal monoformness theorem. Finally transfer monoformness to $`V^\vee`$ by the canonical comparison. Apply the simple quotient theorem for a finitely generated module with monoform restricted dual. $`\square`$
