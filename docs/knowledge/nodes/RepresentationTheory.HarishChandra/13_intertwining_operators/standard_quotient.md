---
id: unitary_shimura.standard_quotient
title: The Langlands quotient with the canonical compact pairing
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.long_parabolic
- harish_chandra.canonical_dual
- harish_chandra.opposite_traces
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardQuotient
  declarations:
  - Langlands.RealCoveringGroups.standard_quotient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Langlands quotient with the canonical compact pairing

**Notation.** Let $`P`$ and $`\bar P`$ be parabolics with common Levi $`L`$.
Write $`H=K\cap L`$, $`\mathfrak n`$ for the nilradical of $`\mathfrak p`$,
and $`\overline{\mathfrak n}`$ for that of $`\overline{\mathfrak p}`$.
For every irreducible admissible $`(\mathfrak l,H)`$-module $`E`$ and every
Lie character $`\nu`$ of $`\mathfrak l`$ put

$$
 X=I_P(E,\nu),\qquad D=I_P(E^\vee,-\nu),\qquad Y=I_{\bar P}(E,\nu).
$$

The superscript $`\vee`$ denotes the finite contragredient. Write $`q_X`$,
$`q_D`$ and $`q_Y`$ for the three evaluations at the identity.

**Theorem.** Assume the following algebraic hypotheses.

1. The compact inclusions, the splitting of $`\mathfrak p+\mathfrak k`$,
   the infinitesimal compatibility, the invariance under $`H`$ and the
   vanishing traces are as in [[node:harish_chandra.canonical_dual|the
   compact duality theorem]].
2. The two Levi inclusions agree in $`\mathfrak g`$, and addition gives
   $`\overline{\mathfrak p}\oplus\mathfrak n\simeq\mathfrak g`$.
3. An element $`a\in\overline{\mathfrak p}`$ fixed by $`H`$ centralizes
   the common Levi, and $`\overline{\mathfrak n}`$ is spanned by
   eigenvectors of $`\mathrm{ad}(a)`$ with strictly negative real
   eigenvalues.

There exists an isomorphism $`b\colon D\to X^\vee`$ characterized by
compact averaging of $`(w,v)\mapsto q_D(w)(q_X(v))`$. Put
$`e(f)=q_D(b^{-1}f)`$. Suppose that the coefficients of $`X`$ along $`a`$
are analytic with their prescribed derivatives and satisfy the open
cell formula of [[node:unitary_shimura.long_parabolic|the long operator
theorem]]. Suppose that $`e(f)=0`$ implies $`B_{v,f}(n,1)=0`$ almost
everywhere for every $`v\in X`$ and that one of the indicated integrals
is nonzero. Then $`X`$ is a Harish-Chandra module and there is a unique
intertwiner $`T\colon X\to Y`$ satisfying

$$
 e(f)(q_Y(Tv))=\int_{\bar N}B_{v,f}(n,1)\thinspace dn\qquad(v\in X,\space f\in X^\vee).
$$

Its kernel contains every proper submodule of $`X`$. Its image is an
irreducible Harish-Chandra module and for every irreducible quotient
$`q\colon X\twoheadrightarrow Z`$ there is a unique isomorphism
$`\alpha\colon Z\to\mathrm{im}T`$ with $`\alpha q(v)=Tv`$.

For each proper submodule $`C`$ of the source, every
$`(\mathfrak g,K)`$-homomorphism from $`C`$ to the image vanishes.

**Proof.** By compact duality there is such an isomorphism $`b`$.
Evaluation after $`b^{-1}`$ is a parabolic morphism with separating
translates. The direct sum in (2) gives
[[node:harish_chandra.opposite_traces|opposite half traces]]. Apply
the long operator theorem with this evaluation. $`\square`$

**Remark.** For a Langlands standard module the inducing representation
is irreducible tempered and the real part of the inducing parameter is
strictly positive for the roots of $`\mathfrak n`$. The passage from these
conditions on a real group to the analytic hypotheses is a further
assertion.
