---
id: harish_chandra.iwasawa_projection
title: Regular coefficients of the linear Iwasawa projections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inverse_differential
- harish_chandra.iwasawa_expansion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IwasawaProjection
  declarations:
  - Langlands.HarishChandra.Jacquet.iwasawa_projection
  - Langlands.HarishChandra.Jacquet.iwasawa_transverse
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular coefficients of the linear Iwasawa projections

**Proposition.** Let $`H_i`$ be split directions, $`Z_j`$ compact
directions, and $`N`$ a set spanning a subspace $`\mathfrak n`$. Suppose
that linear forms $`s_i,r_j`$ satisfy

$$
 Y\equiv\sum_i s_i(Y)H_i-\sum_j r_j(Y)Z_j\pmod{\mathfrak n}
$$

for every $`Y`$. For any $`X,Y`$ there are regular coefficients $`b_i,c_j`$
of the Iwasawa expansion of $`\mathrm{Ad}(k^{-1})X`$ with
constant term $`Y`$. They satisfy

$$
 b_i(k)=s_i(\mathrm{Ad}(k^{-1})X-Y),\qquad
 c_j(k)=r_j(\mathrm{Ad}(k^{-1})X-Y).
$$

If $`r_j(X_i)=\delta_{ij}`$, the matrix of compact coefficients for
$`X_i`$ with constant term zero has determinant one at the identity.

**Proof.** The adjoint representation is rational. The inverse
coefficients are regular, and subtraction of the value on $`Y`$
preserves regularity. Apply the linear expansion to
$`\mathrm{Ad}(k^{-1})X-Y`$ and add $`Y`$. Evaluation at the
identity commutes with taking a determinant and gives the identity
matrix. $`\square`$
