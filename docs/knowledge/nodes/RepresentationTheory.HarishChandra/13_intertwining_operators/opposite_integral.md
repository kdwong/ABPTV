---
id: unitary_shimura.opposite_integral
title: From evaluation at the identity to integration at every point
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.parabolic_integrals
- unitary_shimura.standard_quotient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.OppositeIntegral
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.of_opposite
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# From evaluation at the identity to integration at every point

**Notation.** Write $`G=\bar N L K_{\mathbb R}`$. Distinguish the
compact group $`K_{\mathbb R}`$ from its algebraic complexification.
Let $`dn`$ be right invariant on $`\bar N`$, and let $`d(l)`$ be the
factor by which $`n\mapsto l^{-1}nl`$ pushes $`dn`$ forward. Write
$`\Lambda`$ for a topological space of test vectors and $`l^\ast`$ for
the prescribed transformation of tests by $`l\in L`$.

**Theorem.** Let $`A\colon V\to W`$ be an intertwiner of two algebraic
modules with scalar section evaluations $`F_v(x,\xi)`$, $`J_w(x,\xi)`$
for $`x\in G`$, $`\xi\in\Lambda`$. Assume that these functions of $`x`$
are measurable on the required translates, and that they satisfy
the following covariance formulas with a scalar $`c(l)`$.

$$
 F_v(lxk,\xi)=c(l)F_{kv}(x,l^\ast\xi),\quad
 J_w(nlk,\xi)=c(l)d(l)J_{kw}(1,l^\ast\xi).
$$

Assume that $`\int_{\bar N} F_v(y,\xi)\thinspace dy`$ converges absolutely for
every $`v,\xi`$, and that the integral and $`J_w(1,\xi)`$ depend
continuously on $`\xi`$. Suppose

$$
 J_{Av}(1,\xi)=\int_{\bar N}F_v(y,\xi)\thinspace dy
$$

for every $`v`$ and for $`\xi`$ in a dense range. Then $`A`$ realizes the
[[node:unitary_shimura.parabolic_integrals|standard integral]] at
every point of $`G`$.

**Proof.** Continuity gives the identity for all tests. For $`x=nlk`$,
substitute $`y\mapsto l^{-1}ynl`$ in the integral of $`F_v(yx,\xi)`$.
The pushforward of the measure is $`d(l)\thinspace dy`$. Covariance gives
absolute convergence and the value
$`c(l)d(l)J_{A(kv)}(1,l^\ast\xi)=J_{Av}(x,\xi)`$. $`\square`$

**Remark.** In normalized induction one takes $`c(l)`$ to include
$`\delta_P(l)^{1/2}`$ and the inducing character, and
$`d(l)=\delta_P(l)^{-1}`$. This converts the exponent to the one for
$`\bar P`$. The identity at $`1`$ on finite tests is the conclusion of
[[node:unitary_shimura.standard_quotient|the quotient theorem]]
once the section pairings have been identified.
