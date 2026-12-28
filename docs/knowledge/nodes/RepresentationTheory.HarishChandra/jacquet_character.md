---
id: harish_chandra.jacquet_character
title: The extremal character on dual evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_roots
- harish_chandra.simple_parameter
- harish_chandra.dual_evaluation
- harish_chandra.parabolic_covariance
- harish_chandra.opposite_traces
- harish_chandra.opposite_decomposition
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetCharacter
  declarations:
  - Langlands.HarishChandra.Parabolic.central_scalar
  - Langlands.HarishChandra.Parabolic.Opposite.trace_eq
  - Langlands.HarishChandra.Parabolic.dualEvaluation_weight
  - Langlands.HarishChandra.Parabolic.dualEvaluation_radical
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The extremal character on dual evaluation

**Proposition.** Let $`P,\overline P`$ be opposite parabolics with
grading element $`a`$ in the common Levi. Suppose both the ambient and
the Levi Lie algebra are reductive. The half traces on the Levi satisfy
$`\rho_{\overline P}=-\rho_P`$. On every irreducible admissible
$`(\mathfrak m,H)`$-module $`E`$, $`a`$ acts by a scalar $`\omega`$.
For any parabolic morphism from $`D=V^\vee`$ to
$`E^\vee\otimes\mathbb C_{\rho_P-\nu}`$ let $`e:D\to E^*`$ be the
resulting map. Then

$$
e(af)=(\rho_P(a)-\nu(a)-\omega)e(f),\qquad e(\mathfrak nD)=0.
$$

**Proof.** The trace formula follows by taking traces in
$`\mathfrak g=\overline{\mathfrak p}\oplus\mathfrak n`$.
As $`a`$ is central and fixed by $`H`$, its action is an endomorphism
of $`E`$. Apply Schur's lemma. The action on the contragredient is the
negative transpose. Adding the normalized twist gives the stated
scalar. Each positive generator of the nilradical acts trivially on
the parabolic inducing module, since the Levi projection and the
half trace both vanish on it. These elements span the nilradical.
$`\square`$
