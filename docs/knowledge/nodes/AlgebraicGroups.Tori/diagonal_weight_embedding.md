---
id: tori.diagonal_weight_embedding
title: The diagonal representation of a split torus
kind: theorem
status: proved
primary_topic: AlgebraicGroups.Tori
topics:
- AlgebraicGroups.Tori
uses:
- tori.split_torus_scheme
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.Tori.DiagonalWeightEmbedding
  declarations:
  - Langlands.Tori.exists_closedImmersion_diagonalWeights
verification:
  alignment: pending
---

# The diagonal representation of a split torus

**Proposition.** Let $`k`$ be a field and let $`L`$ be a finite free abelian
group. If $`w_1,\ldots,w_n\in L`$ generate $`L`$, the representation of
$`\mathrm{Spec}k[L]`$ on $`k^n`$ with diagonal weights $`w_i`$
is a closed immersion into $`\mathrm{GL}_{n,k}`$. On points over
a commutative $`k`$-algebra $`A`$, a homomorphism $`\varphi:k[L]\to A`$
gives the diagonal matrix with entries $`\varphi(e^{w_i})`$.

**Proof.** In the standard basis of $`k^n`$, send the $`i`$th basis vector
to its tensor product with the group-like monomial $`e^{w_i}`$. The
counit and comultiplication identities give a comodule. Its coefficient
matrix is diagonal with entries $`e^{w_i}`$, which proves the formula on
points. The image of the coordinate map contains these monomials
and their inverses, hence it contains every monomial because the
weights generate $`L`$. It therefore contains the group algebra.
Taking spectra of the surjective coordinate map gives the closed
immersion. $`\square`$
