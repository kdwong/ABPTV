---
id: unitary_shimura.parabolic_integrals
title: Composition of standard intertwining integrals
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.pair_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.ParabolicIntegrals
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral
  - Langlands.RealCoveringGroups.StandardIntegral.unique
  - Langlands.RealCoveringGroups.StandardIntegral.identity
  - Langlands.RealCoveringGroups.StandardIntegral.of_comp
  - Langlands.RealCoveringGroups.StandardIntegral.comp
  - Langlands.RealCoveringGroups.StandardIntegral.rescale_comp
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Composition of standard intertwining integrals

**Definition.** Let $`P_i`$ be parabolics with common Levi $`L`$, and set
$`U_{ji}=N_j\cap\bar N_i`$. Let $`\mu_{ij}`$ be Haar measure on $`U_{ji}`$,
viewed as a measure on $`G`$ by inclusion. In the right translation
convention the ordinary standard integral is specified by

$$
 (A_{ji}v)(x)=\int_G v(nx)\thinspace d\mu_{ij}(n).
$$

The equality is tested against a separating family of linear functionals
on the inducing representation. In particular no completeness of the
algebraic inducing space is required.

**Lemma.** Suppose $`A_{10},A_{21}`$ satisfy the integral formulas,
the direct scalar integrands for $`0\to2`$ are absolutely integrable,
and $`(b,a)\mapsto ab`$ carries $`\mu_{12}\otimes\mu_{01}`$ to $`\mu_{02}`$.
Then $`A_{21}A_{10}`$ satisfies the direct integral formula. No operator
for $`0\to2`$ is assumed to exist.

**Proof.** Apply Fubini's theorem to the pullback of the direct scalar
integrand and perform the integral in $`a`$ first. The resulting inner
integral is the coefficient of $`A_{10}v`$ at $`bx`$, and the outer integral
is the coefficient of $`A_{21}A_{10}v`$ at $`x`$. $`\square`$

**Theorem.** Suppose the three integrals for $`P_0,P_1,P_2`$ converge
absolutely on these coefficients and their target realizations are
faithful. Suppose that under $`(b,a)\mapsto ab`$ the product measure
$`\mu_{12}\otimes\mu_{01}`$ has image $`\mu_{02}`$. Then
$`A_{20}=A_{21}A_{10}`$. If each integral is multiplied by a scalar,
the equality persists when the scalar for $`02`$ is the product of
the scalars for $`12`$ and $`01`$.

**Proof.** Fix $`v,x`$ and a test functional $`\lambda`$.
The measure identity gives

$$
  \lambda((A_{20}v)(x))=
  \int_{G\times G}\lambda(v(abx))\thinspace d(\mu_{12}\otimes\mu_{01})(b,a).
$$

Absolute integrability of the left integrand before the substitution
implies absolute integrability of the pullback. Fubini's theorem gives
$`\int_G\lambda((A_{10}v)(bx))\thinspace d\mu_{12}(b)`$.
This is the coefficient of $`A_{21}A_{10}v`$. Separation gives equality.
The scalar assertion follows from linearity. $`\square`$

For a minimal string of associated parabolics the required normalization
of the measures is the one used in [Knapp and Stein, II, §§2, 4, 7](https://www.math.stonybrook.edu/~aknapp/pdf-files/int-ops2-1980.pdf).
This result concerns ordinary integrals. An identity after meromorphic
continuation requires a separate argument.
