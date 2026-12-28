---
id: harish_chandra.bounded_exponents
title: Uniform ordinary exponent bounds on submodules
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_power
- harish_chandra.ordinary_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundedExponents
  declarations:
  - Langlands.HarishChandra.Jacquet.act
  - Langlands.HarishChandra.Jacquet.act_power
  - Langlands.HarishChandra.Jacquet.HasBoundedExponents
  - Langlands.HarishChandra.Jacquet.HasBoundedExponents.quotient
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Uniform ordinary exponent bounds on submodules

**Definition.** Set $`NU=\sum_{Y\in N}YU`$ for a set of
endomorphisms $`N`$ and a subspace $`U`$. Fix a grading element
$`H`$, bounds $`b,c\in\mathbb R`$, and a Lie homomorphism
$`i:\mathfrak u\to\mathfrak g`$. Uniform ordinary exponent bounds
on $`V`$ mean that $`b\le\mathrm{Re}\eta\le c`$ for every
exponent $`\eta`$ of an $`H`$-eigenform on $`U/\mathfrak uU`$,
for every $`(\mathfrak g,K)`$-submodule $`U\subseteq V`$.
A form on $`U`$ can be extended linearly to $`V`$.

**Lemma.** This condition is inherited by quotients.

**Proof.** Take the inverse image of the submodule and pull
the form back along the quotient map. It stays nonzero by
surjectivity, and the two action identities are preserved by
intertwining. $`\square`$
