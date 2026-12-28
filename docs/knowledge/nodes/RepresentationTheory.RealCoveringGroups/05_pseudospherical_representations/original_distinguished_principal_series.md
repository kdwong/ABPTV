---
id: unitary_shimura.original_distinguished_principal_series
title: Distinguished constituents from the original geometric Borel
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.normalized_principal_series
- unitary_shimura.smooth_cover_product_factors
- unitary_shimura.simply_connected_subgroup_lift
- unitary_shimura.smooth_compact_realization
- unitary_shimura.distinguished_induced_constituent
- unitary_shimura.linear_pseudospherical_criteria
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 5.5 and Proposition 5.6, pp. 718-719
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.VectorGroupHom
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries
  declarations:
  - Langlands.RealCoveringGroups.nonempty_equiv_inducingType_of_normalizedPrincipalSeries_subquotient
  - Langlands.RealCoveringGroups.cartan_retraction_compact_intersection
  - Langlands.RealCoveringGroups.vectorGroupHom_eq_one_of_sq_eq_one
  - Langlands.RealCoveringGroups.normalizedPrincipalSeries_properties_of_cartan_retraction
  - Langlands.RealCoveringGroups.exists_covering_distinguishedPrincipalSeries_of_cartan_factors
  - Langlands.RealCoveringGroups.exists_normalizedPrincipalSeries_compactOrbit_of_cartan_retraction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Distinguished constituents from the original geometric Borel

Use the fixed split-group conventions. Let $`\mathbf G`$ be a smooth
geometrically connected affine group over $`\mathbb R`$, with a geometric
maximal torus $`\mathbf T`$ which is split over $`\mathbb R`$, a geometric
Borel subgroup $`\mathbf B\supseteq\mathbf T`$, and an algebraic Cartan
involution with compact real form. Write $`G=\mathbf G(\mathbb R)`$,
$`Q=\mathbf B(\mathbb R)`$, and let $`K`$ be the fixed subgroup of the
Cartan involution. Retain explicitly the comparison

$$
Q\cap\theta(Q)=\mathbf T(\mathbb R).
$$

Let $`M=Q\cap K`$.

**Theorem.** There exist a continuous retraction $`m:Q\to M`$, a
smooth homomorphism $`\ell:Q\to\mathfrak a`$ to the additive group of
the split Cartan algebra, and smooth maps $`b:G\to Q`$ and $`k:G\to K`$
such that $`g=b(g)k(g)`$ and $`m(b(g))=1`$ for every $`g\in G`$.
For the algebraic projection $`r:\mathbf B\to\mathbf T`$ with section
the given torus inclusion, one has

$$
r(x)=m(x)\exp(\ell(x))\qquad (x\in Q).
$$

For every smooth central double cover $`p:\widetilde G\to G`$ there are a
continuous retraction $`\widetilde m:p^{-1}(Q)\to p^{-1}(M)`$
satisfying $`p\widetilde m=mp`$ and smooth factors
$`\widetilde b:\widetilde G\to p^{-1}(Q)`$ and
$`\widetilde k:\widetilde G\to p^{-1}(K)`$ with
$`x=\widetilde b(x)\widetilde k(x)`$ for all $`x\in\widetilde G`$.

Suppose that a finite-dimensional irreducible complex representation
$`\widetilde\delta`$ of $`p^{-1}(M)`$ extends to a smooth representation
$`\mu`$ of $`p^{-1}(K)`$. The compact-finite part of the normalized principal
series defined by $`\widetilde m`$ and $`\ell\circ p`$ is admissible, and
$`\mu`$ occurs with multiplicity one. Up to isomorphism, exactly one
simple subquotient for the compact action and the complexified Lie
algebra action contains $`\mu`$, with multiplicity one.

The assertion holds for every complex inducing parameter and every
original finite positive-root set used to form the half-sum. In
particular, the inducing representation may be genuine and need not
descend to the linear group.

**Proof.** Apply the [[node:unitary_shimura.linear_pseudospherical_criteria|construction of the split Cartan and Borel factors]]
to the specified torus and Borel. It gives $`s,r,m,\ell,b,k`$ with the
identities above. In particular, $`\ker m`$ is simply connected and locally
path connected, $`M`$ is finite, and $`x^2=1`$ for all $`x\in M`$.

Restrict the covering first to $`p^{-1}(Q)\to Q`$, then to the inverse
image of $`\ker m`$. The canonical continuous homomorphic section over
$`\ker m`$ lifts $`b\circ p`$. Divide the original covering-group element
by this lifted first factor to construct its compact factor. The
restricted covering projections are local diffeomorphisms for the
pulled-back atlases, so the resulting factors are smooth. The covering
Cartan retraction theorem, applied to these original maps and their
simply connected kernel, constructs $`\widetilde m`$, with its retraction
and commuting identities. The inverse image of $`M`$ is finite, and the
inverse image of $`K`$ is compact.

For $`x\in M`$, the equality $`2\ell(x)=\ell(x^2)=0`$ implies
$`\ell(x)=0`$. Hence
$`\ell\circ p`$ vanishes on $`p^{-1}(M)`$. The normalized inducing action
therefore restricts to exactly $`\widetilde\delta`$ on the compact
inducing intersection. Its orbit maps are smooth because the finite
Cartan projection is continuous and the split logarithm is smooth.
The retraction identifies the restriction of the compact extension to
this intersection with the pullback of the irreducible Cartan type
along the canonical isomorphism. In particular the restriction is
irreducible.
Apply the smooth compact-realization theorem to the constructed factors.
Frobenius reciprocity identifies the multiplicity space with
$`\mathrm{End}_{p^{-1}(M)}(\widetilde\delta)`$, which has complex
dimension one by Schur's lemma. Evaluation at the identity gives
admissibility, and the smooth compact-finite realization gives smooth
local finiteness.

Finally apply the distinguished-subquotient theorem to the algebra
generated by the actual compact action and actual complexified
differentiated right translation. The unique irreducible subquotient
containing the compact type has multiplicity one. That argument does
not require finite length of the full induced module. $`\square`$

**Scope.** Existence of the smooth compact extension is supplied here.
Its construction for the original pseudospherical type belongs to the
compact-extension theorem. The Borel-intersection comparison remains
explicit. Finite generation and finite length of the full induced
module, its formulation by a composition series, the Langlands
subquotient comparison, and uniqueness among all irreducible modules
with a fixed infinitesimal character are separate assertions.

**Formal verification.** The covering assertion holds for every choice of
the stated factors with $`\ker m`$ simply connected and locally path
connected. The construction of the base factors supplies both properties.
