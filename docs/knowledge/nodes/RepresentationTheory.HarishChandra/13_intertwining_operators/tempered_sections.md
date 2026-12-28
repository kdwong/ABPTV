---
id: unitary_shimura.tempered_sections
title: The open cell majorant for irreducible tempered inducing modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.langlands_quotient
- unitary_shimura.section_bound
- unitary_shimura.weak_coefficients
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedSections
  declarations:
  - Langlands.RealCoveringGroups.Iwasawa.tempered_sections
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The open cell majorant for irreducible tempered inducing modules

Let $`\pi`$ be a representation of the real Levi group on $`S`$. Suppose
that $`j:E\to S`$ and $`\Lambda:F\to S^*`$ are linear maps, where in
the application $`F=E^\vee`$. Write the values of the two compact
restrictions at the identity as $`j q(v)`$ and $`\Lambda q'(w)`$.
Assume the real parabolic actions on the two spaces of values satisfy

$$
 \sigma(y(n))j(x)=z(n)\pi(m(n))j(x),\qquad
 [\delta(y(n))\Lambda(\xi)](../../RepresentationTheory.RealCoveringGroups/13_intertwining_operators/s)
   =z'(n)\Lambda(\xi)(\pi(m(n)^{-1})s).
$$

**Proposition.** Assume the hypotheses on the scalar Iwasawa functions,
Levi length, measures and contraction of
[[node:unitary_shimura.weak_coefficients|the scalar estimate]].
Suppose that for each $`x\in E,\xi\in F`$ there are $`C\ge 0`$
and $`d\in\mathbb N`$ such that

$$
 |\Lambda(\xi)(\pi(m)j(x))|\le C(1+\ell(m))^d\Xi_M(m)
 \qquad(m\in M).
$$

Then the uniform integrable majorant required in the
[[node:unitary_shimura.langlands_quotient|long operator theorem]]
exists for all pairs of sections with the above compact restrictions
and parabolic actions.

**Proof.** At the two parabolic components $`y(n)`$ and $`y(c_t n)`$
the pairing with fixed $`x,\xi`$ is

$$
 z(n)z'(c_t n)\Lambda(\xi)
   \bigl(\pi(m(c_t n)^{-1}m(n))j(x)\bigr).
$$

The scalar estimate applies to this expression. Take $`x=q(v)`$
and $`\xi=q'(w)`$, and apply
[[node:unitary_shimura.section_bound|the estimate on compact translates]].
$`\square`$
