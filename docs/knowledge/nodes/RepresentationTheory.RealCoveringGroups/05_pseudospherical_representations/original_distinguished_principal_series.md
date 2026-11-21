---
id: unitary_shimura.original_distinguished_principal_series
title: Distinguished constituents from the original geometric Borel
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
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
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricDistinguishedConstituent
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDistinguishedPrincipalSeries
  declarations:
  - Langlands.RealCoveringGroups.exists_original_geometric_distinguishedPrincipalSeries
  - Langlands.RealCoveringGroups.nonempty_equiv_inducingType_of_normalizedPrincipalSeries_subquotient
  - Langlands.RealCoveringGroups.cartan_retraction_compact_intersection
  - Langlands.RealCoveringGroups.exists_normalizedPrincipalSeries_compactOrbit_of_cartan_retraction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Distinguished constituents from the original geometric Borel

Use the fixed split-group conventions. Let \(\mathbf G\) be a smooth
geometrically connected affine group over \(\mathbb R\), with a geometric
maximal torus \(\mathbf T\) which is split over \(\mathbb R\), a geometric
Borel subgroup \(\mathbf B\supseteq\mathbf T\), and an algebraic Cartan
involution with compact real form. Write \(G=\mathbf G(\mathbb R)\),
\(Q=\mathbf B(\mathbb R)\), and let \(K\) be the fixed subgroup of the
Cartan involution. Retain explicitly the comparison
\[
Q\cap\theta(Q)=\mathbf T(\mathbb R).
\]
Let \(M=Q\cap K\).

**Theorem.** The original torus and Borel give a continuous retraction
\(m:Q\to M\), a smooth split logarithm \(\ell:Q\to\mathfrak a\), and
smooth global Iwasawa factors \(b:G\to Q\) and \(k:G\to K\) with
\(b(g)k(g)=g\) and \(m(b(g))=1\). The same original maps are used for
every inducing parameter and type. They are returned with the original
algebraic Borel section \(s:\mathbf T\to\mathbf B\) and projection
\(r:\mathbf B\to\mathbf T\), with \(s\) the original torus inclusion and
\(r\circ s=\operatorname{id}\). For \(x\in Q\), their same split-factor
identity is
\[
r(x)=m(x)\exp(\ell(x)),
\]
viewed in the original group through the original torus inclusion. This
identifies the inducing logarithm with the positive split component of
the original algebraic projection, rather than an arbitrary smooth
additive map. Let \(p:\widetilde G\to G\) be any smooth
central double cover. The actual inverse-image subgroups have their
pulled-back Lie atlases and admit smooth global Iwasawa factors
\(\widetilde b:\widetilde G\to p^{-1}(Q)\) and
\(\widetilde k:\widetilde G\to p^{-1}(K)\), with
\(\widetilde b(x)\widetilde k(x)=x\). These factors are retained with
the same inducing maps in the conclusion. There is a continuous retraction
\[
\widetilde m:p^{-1}(Q)\longrightarrow p^{-1}(M)
\]
which commutes with \(p\) and \(m\).

For every finite-dimensional irreducible complex representation
\(\widetilde\delta\) of \(p^{-1}(M)\) and every smooth compact
representation \(\mu\) of \(p^{-1}(K)\) on the same vector space whose
restriction equals \(\widetilde\delta\), the original normalized
principal series with split logarithm \(\ell\circ p\) is smooth locally
finite and admissible under \(p^{-1}(K)\). The multiplicity of \(\mu\)
is one. For the complexification of its actual differentiated right
translation action, it has an irreducible subquotient containing \(\mu\)
with multiplicity one. Every irreducible subquotient containing \(\mu\)
is isomorphic to this one.

The assertion holds for every complex inducing parameter and every
original finite positive-root set used to form the half-sum. In
particular, the inducing representation may be genuine and need not
descend to the linear group.

**Proof.** The original split-torus and geometric Borel constructions give
a continuous finite Cartan retraction \(m\), a smooth additive split
logarithm \(\ell\), and smooth factors \(g=b(g)k(g)\), chosen so that
\(m(b(g))=1\). Their original inducing kernel \(\ker m\) is contractible,
simply connected and locally path connected. The construction uses the
original Cartan differential image and the positive-root differential
image of the original Borel; the compact and Borel tangent images are
complementary. The geometric Borel hypothesis gives closedness of the
Borel inclusion. The displayed Borel-intersection comparison identifies
the original finite Cartan, and its elements have square one.

Restrict the covering first to \(p^{-1}(Q)\to Q\), then to the inverse
image of \(\ker m\). The canonical continuous homomorphic section over
\(\ker m\) lifts \(b\circ p\). Divide the original covering-group element
by this lifted first factor to construct its compact factor. The
restricted covering projections are local diffeomorphisms for the
pulled-back atlases, so the resulting factors are smooth. The covering
Cartan retraction theorem, applied to these original maps and their
simply connected kernel, constructs \(\widetilde m\), with its retraction
and commuting identities. The inverse image of \(M\) is finite, and the
inverse image of \(K\) is compact.

Every additive homomorphism to a real vector space vanishes on an
element of order two. Thus \(\ell\) vanishes on \(M\), and
\(\ell\circ p\) vanishes on \(p^{-1}(M)\). The normalized inducing action
therefore restricts to exactly \(\widetilde\delta\) on the compact
inducing intersection. Its orbit maps are smooth because the finite
Cartan projection is continuous and the split logarithm is smooth.
The retraction identifies the restriction of the compact extension to
this intersection with the pullback of the irreducible Cartan type
along the canonical isomorphism. In particular the restriction is
irreducible.
Apply the smooth compact-realization theorem to the constructed factors.
Frobenius reciprocity identifies the multiplicity space with
\(\operatorname{End}_{p^{-1}(M)}(\widetilde\delta)\), which has complex
dimension one by Schur's lemma. Evaluation at the identity gives
admissibility, and the smooth compact-finite realization gives smooth
local finiteness.

Finally apply the distinguished-subquotient theorem to the algebra
generated by the actual compact action and actual complexified
differentiated right translation. The unique irreducible subquotient
containing the compact type has multiplicity one. That argument does
not require finite length of the full induced module. \(\square\)

**Scope.** Existence of the smooth compact extension is supplied here.
Its construction for the original pseudospherical type belongs to the
compact-extension theorem. The Borel-intersection comparison remains
explicit. Finite generation and finite length of the full induced
module, its formulation by a composition series, the Langlands
subquotient comparison, and uniqueness among all irreducible modules
with a fixed infinitesimal character are separate assertions.

**Verification.** The complete displayed theorem is formally verified
using only standard axioms.

