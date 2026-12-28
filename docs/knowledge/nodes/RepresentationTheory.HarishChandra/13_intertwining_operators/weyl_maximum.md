---
id: unitary_shimura.weyl_maximum
title: Dominance on a Weyl orbit
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.positive_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylMaximum
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_maximum
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Dominance on a Weyl orbit

**Proposition.** Let $`\Delta`$ be a base of a finite reduced crystallographic
root system in $`U`$. Suppose that $`\omega\in U`$ and $`x\in U^*`$ satisfy
$`\langle\omega,\alpha_i^\vee\rangle\geq 0`$ and $`x(\alpha_i)\geq0`$ for
all simple roots $`\alpha_i`$. Then $`x(w\omega)\leq x(\omega)`$ for all
Weyl elements $`w`$.

**Proof.** Take a reduced expression. The assertion holds for the empty
expression. Write a nonempty expression as $`s_i v`$. Then
$`v^{-1}\alpha_i`$ is positive. Its coroot is a nonnegative integral
combination of simple coroots. Thus

$$
x(s_i v\omega)=x(v\omega)-
\langle\omega,v^{-1}\alpha_i^\vee\rangle x(\alpha_i)\leq x(v\omega).
$$

Induction on the length proves the assertion. $`\square`$
