---
id: unitary_shimura.product_image
title: The simple image of the product of adjacent intertwiners
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.open_cell_formula
- unitary_shimura.rank_one_construction
- harish_chandra.long_operator
- unitary_shimura.open_cell_translation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.ProductImage
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.at_identity
  - Langlands.RealCoveringGroups.StandardIntegral.langlands_quotient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The simple image of the product of adjacent intertwiners

**Lemma.** Let $`T`$ be given by the standard scalar integral for a measure
$`\iota_*\mu`$ on $`G`$. Write $`F_v(x,\lambda)`$ and $`J_y(x,\lambda)`$ for
the source and target coefficients. Then

$$
 J_{Tv}(1,\lambda)=\int F_v(\iota(n),\lambda)\thinspace d\mu(n).
$$

**Proof.** Use $`x=1`$ in the integral formula and apply the change of
measure theorem. $`\square`$

**Theorem.** Let $`X,Y`$ be $`(\mathfrak g,K)`$-modules, and let
$`p\colon Y\to E`$ be a homomorphism for the opposite parabolic pair with
$`E`$ irreducible. Let $`e\colon X^\vee\to E^*`$ be linear. Suppose that the
translates of $`p`$ and of $`e`$ separate $`Y`$ and $`X^\vee`$, respectively.
Assume the hypotheses of the lemma with $`T\colon X\to Y`$, and suppose
there is a choice of test $`\lambda_f`$ for every $`f\in X^\vee`$ such that

$$
 J_y(1,\lambda_f)=(ef)(p(y)),\qquad
 F_v(\iota(n),\lambda_f)=B_{v,f}(n,1)
$$

for all $`y,v`$ and almost every $`n`$. Assume the
[[node:unitary_shimura.open_cell_formula|open cell formula]] for
real analytic coefficients on a one-parameter subgroup with infinitesimal
generator $`A`$, and assume one leading integral is nonzero.
Then $`\ker T`$ is the greatest proper submodule of $`X`$, $`\mathrm{im}T`$
is irreducible, and each surjection $`q\colon X\to Z`$ onto a simple module
induces a unique isomorphism $`Z\to\mathrm{im}T`$ carrying $`q(v)`$ to
$`Tv`$ for every $`v\in X`$. This applies to each product in the
[[node:unitary_shimura.rank_one_construction|construction from adjacent operators]]
when the terminal parabolic is opposite.

**Proof.** By the lemma the leading coefficient is $`(ef)(p(Tv))`$.
Nonvanishing implies $`T\ne0`$. If $`f`$ annihilates all translates of $`v`$
under the two actions, it annihilates $`A^m v`$ for every $`m\ge0`$.
The coefficient is identically zero by analyticity, hence its rescaled
limit is zero. The [[node:harish_chandra.long_operator|kernel criterion]]
now gives the asserted greatest proper submodule. The simple image and
the universal assertion follow from the first isomorphism theorem.
$`\square`$
