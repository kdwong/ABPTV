---
id: unitary_shimura.algebraic_adjoint_graph
title: Algebraic closure of the connected Lie graph
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
- AlgebraicGroups.ReductiveGroups
uses:
- affine_group_schemes.real_points_affine_product
- unitary_shimura.real_subgroup_closure
- unitary_shimura.algebraic_cartan_lie_comparison
- unitary_shimura.algebraic_adjoint_differential
- unitary_shimura.algebraic_hom_etale
- reductive_groups.etale_central_isogeny
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointGraph
  declarations:
  - Langlands.RealCoveringGroups.exists_algebraicAdjointGraphClosure
  - Langlands.RealCoveringGroups.exists_algebraicGraphClosure_bijective_differentials
  - Langlands.RealCoveringGroups.exists_etale_centralIsogeny_with_tangentLieEquiv
  - Langlands.RealCoveringGroups.exists_etale_centralIsogeny_of_tangentLieEquiv
verification:
  alignment: pending
---

# Algebraic closure of the connected Lie graph

**Proposition.** Let $`G,H`$ be smooth affine real algebraic groups
and let $`e:\mathfrak g\to\mathfrak h`$ be an isomorphism of their real
tangent Lie algebras. Let $`A`$ be the connected immersed real Lie
subgroup of $`G(\mathbb R)\times H(\mathbb R)`$ integrating the graph of
$`e`$, with projections $`a_G,a_H`$. There is a smooth geometrically
connected affine algebraic group $`Q`$ with a closed immersion
$`i:Q\to G\times H`$ through which $`(a_G,a_H)`$ factors continuously
on real points. If $`p_G,p_H`$ are the algebraic projections from $`Q`$,
then for every $`q\in Q(\mathbb R)`$ and $`X\in\mathfrak g`$,

$$
e\bigl(\mathrm{Ad}(p_G(q))X\bigr)
  =\mathrm{Ad}(p_H(q))e(X).
$$

**Proof.** The homomorphism from $`A`$ into the real points of the product
is continuous by continuity of its projections. Apply the Zariski
closure theorem to its connected image. The point map lifts continuously
through the closed immersion of the closure.

The differentials of the projections of $`A`$ satisfy
$`da_H=e\circ da_G`$, with $`da_G`$ surjective. Naturality of the adjoint
action under each projection therefore gives the displayed identity
on the image of $`A`$. For each $`X\in\mathfrak g`$ and
$`\ell\in\mathfrak h^*`$, the two sides paired with $`\ell`$ are regular
functions on the product, by regularity of the adjoint coefficients.
Their difference vanishes on the image of $`A`$ and hence on its
Zariski closure. Linear functionals separate vectors, which gives
the identity on $`Q(\mathbb R)`$. $`\square`$

**Corollary.** If $`\mathfrak h`$ has zero center, both projections
$`p_G,p_H`$ have bijective differentials at the identity, with
$`dp_H=e\circ dp_G`$, and are étale.

**Proof.** Differentiating the adjoint identity gives the relation by
the zero-center hypothesis. The continuous lift from $`A`$ is smooth,
and $`da_G`$ is surjective. Thus $`dp_G`$ is surjective. The pair of
projections is injective on real points, since it is induced by the
closed immersion $`i`$. Its differential is injective because the
homomorphism has trivial kernel. If $`dp_G(Z)=0`$, the relation gives
$`dp_H(Z)=0`$, so $`Z=0`$. Therefore $`dp_G`$ is bijective, and $`dp_H`$ is
bijective because $`e`$ is an isomorphism. The
[[node:unitary_shimura.algebraic_hom_etale|étaleness criterion for smooth affine real groups]]
applies to each projection. $`\square`$

**Corollary.** Assume in addition that $`G`$ and $`H`$ are geometrically
connected, $`G`$ is algebraically simply connected, and $`\mathfrak h`$
has zero center. Then there is an étale central isogeny $`G\to H`$
whose differential is the prescribed isomorphism $`e`$.

**Proof.** Both projections from $`Q`$ are étale central isogenies by the
criterion for geometrically connected affine algebraic groups.
Algebraic simple connectedness of $`G`$ implies that $`p_G`$ is an
isomorphism. Thus $`p_H\circ p_G^{-1}`$ is an étale central isogeny.
Its differential is $`dp_H\circ (dp_G)^{-1}=e`$.
$`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AlgebraicAdjointGraph.lean#L288) includes supplementary proofs for this entry.
